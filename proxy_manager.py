"""
Proxy manager for the Hindi Audio Generator.

Supports:
  * Multi-account Webshare rotating/static pools (editable from the web UI) + `PROXY_URLS` env var
  * Modes: round_robin | failover (use one by one, switch on error) | random | direct
  * HTTP client selection: requests | curl_cffi (Chrome TLS impersonation)
  * Optional `free-proxy` Python package fallback (default OFF; handled gracefully if not installed)
  * Smart cooldown tracking (short cooldown for rotating gateways, 60s for static proxies)
  * Atomic JSON persistence (`proxies_config.json`)
  * Automatic reload when `proxies_config.json` mtime changes
"""
import json
import os
import random
import re
import threading
import time
from typing import Any, Dict, List, Optional, Tuple

import requests as std_requests

try:
    from fp.fp import FreeProxy
    HAS_FREE_PROXY = True
    FREE_PROXY_IMPORT_ERROR = None
except Exception as exc:  # ImportError or OS/DLL load issues (e.g. lxml)
    FreeProxy = None
    HAS_FREE_PROXY = False
    FREE_PROXY_IMPORT_ERROR = f"{type(exc).__name__}: {exc}"

try:
    from curl_cffi import requests as cffi_requests
    HAS_CURL_CFFI = True
    CURL_CFFI_IMPORT_ERROR = None
except Exception as exc:
    cffi_requests = None
    HAS_CURL_CFFI = False
    CURL_CFFI_IMPORT_ERROR = f"{type(exc).__name__}: {exc}"

BASE_DIR = os.path.dirname(os.path.abspath(__file__))
CONFIG_FILE = os.path.join(BASE_DIR, "proxies_config.json")
SCHEMES = ("http://", "https://", "socks5://", "socks5h://")
VALID_MODES = ("round_robin", "failover", "random", "direct")
VALID_HTTP_CLIENTS = ("requests", "curl_cffi")
ACCOUNT_FAIL_THRESHOLD = 3
ACCOUNT_COOLDOWN_SEC = 30

# No credentials in source code: add accounts in the web UI or via PROXY_URLS env var.
DEFAULT_WEBSHARE_ACCOUNTS: List[Dict[str, Any]] = []


def normalize_proxy(raw: str) -> Optional[str]:
    """
    Accepts:  http://user:pass@host:port | user:pass@host:port | host:port
              | host:port:user:pass   (Webshare download format; password may contain ':')
    Returns a full proxy URL, or None if it does not look like a proxy.
    """
    p = (raw or "").strip().rstrip("/")
    if not p or p.startswith("#"):
        return None
    if p.lower().startswith(SCHEMES):
        return p
    if "@" in p:
        return "http://" + p
    parts = p.split(":", 3)
    if len(parts) == 2 and parts[1].isdigit():
        return f"http://{p}"
    if len(parts) == 4 and parts[1].isdigit() and parts[2] and parts[3]:
        host, port, user, pwd = parts
        return f"http://{user}:{pwd}@{host}:{port}"
    return None


def parse_proxy_list(value) -> List[str]:
    """Accept a list or a newline/comma/whitespace separated string; dedupe, keep order."""
    if isinstance(value, str):
        items = re.split(r"[\n,\s]+", value)
    else:
        items = list(value or [])
    out, seen = [], set()
    for item in items:
        n = normalize_proxy(str(item))
        if n and n not in seen:
            seen.add(n)
            out.append(n)
    return out


def is_rotating_proxy(proxy_url: Optional[str]) -> bool:
    """True for gateway URLs (e.g. Webshare `-rotate`) that assign a new exit IP per TCP connection."""
    if not proxy_url:
        return False
    low = proxy_url.lower()
    return "-rotate" in low or "p.webshare.io" in low


def mask(proxy: Optional[str]) -> str:
    """Hide credentials when logging / returning proxies to the UI."""
    if not proxy:
        return "direct"
    return re.sub(r"//[^@/]+@", "//***@", proxy)


def _env_account_key(proxy_url: str) -> str:
    """Group env proxies sharing the same Webshare account username (e.g. id-rotate / id-1..id-10)."""
    m = re.match(r"^[a-z0-9]+://([^:@/]+)(?::[^@/]*)?@([^:/]+)", proxy_url, re.I)
    if m:
        user = m.group(1)
        if "-" in user:
            base, suffix = user.rsplit("-", 1)
            if suffix.lower() == "rotate" or suffix.isdigit():
                return f"env:{base}"
        return f"env:{user}"
    return f"env:{proxy_url}"


class ProxyManager:
    _instance = None
    _singleton_lock = threading.Lock()

    def __new__(cls):
        with cls._singleton_lock:
            if cls._instance is None:
                cls._instance = super().__new__(cls)
                cls._instance._init()
            return cls._instance

    def _init(self):
        self._lock = threading.RLock()
        self._index = 0
        self._config_mtime: Optional[float] = None
        self._cooldowns: Dict[str, float] = {}
        self._account_cooldowns: Dict[str, float] = {}
        self._account_streaks: Dict[str, int] = {}
        self._stats: Dict[str, Dict[str, int]] = {}
        self._free_proxy_pool: List[str] = []
        self._env_proxies: List[str] = []
        self.last_scrape_error: Optional[str] = None
        self.load_config()

    # ── persistence ──────────────────────────────────────────────
    def _maybe_reload(self):
        try:
            mtime = os.path.getmtime(CONFIG_FILE) if os.path.exists(CONFIG_FILE) else None
        except OSError:
            return
        if mtime != self._config_mtime:
            self.load_config()

    def load_config(self):
        cfg: Dict[str, Any] = {}
        config_exists = os.path.exists(CONFIG_FILE)
        mtime: Optional[float] = None
        if config_exists:
            try:
                mtime = os.path.getmtime(CONFIG_FILE)
                with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                    cfg = json.load(f)
            except Exception as e:
                print(f"[ProxyManager] Could not read {CONFIG_FILE}: {e}")

        env_raw = os.environ.get("PROXY_URLS") or os.environ.get("PROXY_URL") or ""
        with self._lock:
            self._config_mtime = mtime
            self.enabled = bool(cfg.get("enabled", True))
            mode = cfg.get("mode", "round_robin")
            self.mode = mode if mode in VALID_MODES else "round_robin"
            hc = cfg.get("http_client", "requests")
            self.http_client = hc if hc in VALID_HTTP_CLIENTS else "requests"
            self.use_free_proxy = bool(cfg.get("use_free_proxy", False))
            self.fallback_direct = bool(cfg.get("fallback_direct", True))
            self._env_proxies = parse_proxy_list(env_raw)

            if "webshare_accounts" in cfg:
                self.webshare_accounts = [
                    {
                        "name": str(a.get("name") or f"Webshare Account {i+1}"),
                        "proxies": parse_proxy_list(a.get("proxies", [])),
                    }
                    for i, a in enumerate(cfg.get("webshare_accounts", []))
                    if isinstance(a, dict)
                ]
            else:
                self.webshare_accounts = [
                    {"name": a["name"], "proxies": list(a["proxies"])}
                    for a in DEFAULT_WEBSHARE_ACCOUNTS
                ]

        if not config_exists:
            self.save_config()

    def save_config(self):
        with self._lock:
            payload = {
                "enabled": self.enabled,
                "mode": self.mode,
                "http_client": self.http_client,
                "use_free_proxy": self.use_free_proxy,
                "fallback_direct": self.fallback_direct,
                "webshare_accounts": self.webshare_accounts,
            }
            tmp = CONFIG_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                json.dump(payload, f, indent=2)
            os.replace(tmp, CONFIG_FILE)
            try:
                self._config_mtime = os.path.getmtime(CONFIG_FILE)
            except OSError:
                pass

    def update_config(self, data: Dict[str, Any]):
        """Apply settings posted by the web UI and persist them."""
        with self._lock:
            if "enabled" in data:
                self.enabled = bool(data["enabled"])
            if data.get("mode") in VALID_MODES:
                self.mode = data["mode"]
            if data.get("http_client") in VALID_HTTP_CLIENTS:
                self.http_client = data["http_client"]
            if "use_free_proxy" in data:
                self.use_free_proxy = bool(data["use_free_proxy"])
            if "fallback_direct" in data:
                self.fallback_direct = bool(data["fallback_direct"])
            if "webshare_accounts" in data:
                accts = []
                for i, a in enumerate(data["webshare_accounts"] or []):
                    if not isinstance(a, dict):
                        continue
                    plist = parse_proxy_list(a.get("proxies", []))
                    name = str(a.get("name") or "").strip() or f"Webshare Account {i+1}"
                    if plist or name:
                        accts.append({"name": name, "proxies": plist})
                self.webshare_accounts = accts
            self._index = 0
            self._account_cooldowns.clear()
            self._account_streaks.clear()
            self.save_config()

    # ── free-proxy fallback scraper ──────────────────────────────
    def scrape_free_proxy(self) -> Optional[str]:
        if not HAS_FREE_PROXY or FreeProxy is None:
            self.last_scrape_error = FREE_PROXY_IMPORT_ERROR or "free-proxy package not installed"
            return None
        try:
            proxy = FreeProxy(rand=True, timeout=2, https=False).get()
            if proxy:
                self.last_scrape_error = None
                with self._lock:
                    if proxy not in self._free_proxy_pool:
                        self._free_proxy_pool.append(proxy)
                        self._free_proxy_pool = self._free_proxy_pool[-20:]
                return proxy
        except Exception as e:
            self.last_scrape_error = f"free-proxy: {e}"
        return None

    # ── pool & selection ─────────────────────────────────────────
    def _proxy_accounts(self) -> Tuple[List[str], Dict[str, str]]:
        """Ordered configured proxies (account by account) and proxy -> account key."""
        self._maybe_reload()
        seen: set = set()
        out: List[str] = []
        acct_map: Dict[str, str] = {}
        for p in self._env_proxies:
            if p not in seen:
                seen.add(p)
                out.append(p)
                acct_map[p] = _env_account_key(p)
        for i, a in enumerate(self.webshare_accounts):
            key = f"acct:{i}"
            for p in a.get("proxies", []):
                if p not in seen:
                    seen.add(p)
                    out.append(p)
                    acct_map[p] = key
        return out, acct_map

    def configured_proxies(self) -> List[str]:
        proxies, _ = self._proxy_accounts()
        return proxies

    def _active_pool_with_accounts(self) -> Tuple[List[str], Dict[str, str]]:
        pool, acct_map = self._proxy_accounts()
        if self.use_free_proxy:
            for p in self._free_proxy_pool:
                if p not in acct_map:
                    pool.append(p)
                    acct_map[p] = "free_proxy"
        now = time.time()
        ok = [
            p for p in pool
            if self._cooldowns.get(p, 0) <= now
            and self._account_cooldowns.get(acct_map.get(p, ""), 0) <= now
        ]
        if ok:
            return ok, acct_map
        rotating = [p for p in pool if is_rotating_proxy(p)]
        if rotating:
            return rotating, acct_map
        if pool:
            return sorted(pool, key=lambda p: self._cooldowns.get(p, 0)), acct_map
        return [], acct_map

    def active_pool(self) -> List[str]:
        pool, _ = self._active_pool_with_accounts()
        return pool

    def is_active(self) -> bool:
        self._maybe_reload()
        return self.enabled and self.mode != "direct"

    def get_proxy_url(self, exclude: Optional[set] = None) -> Optional[str]:
        """Next proxy to use (jumps to a healthy account first on retries), or None for direct."""
        if not self.is_active():
            return None

        active, acct_map = self._active_pool_with_accounts()
        if exclude:
            failed_accts = {acct_map[p] for p in exclude if p in acct_map}
            pool = [p for p in active if p not in exclude and acct_map.get(p) not in failed_accts]
            if not pool:
                pool = [p for p in active if p not in exclude]
            if not pool:
                pool = [p for p in active if is_rotating_proxy(p)]
        else:
            pool = list(active)

        if not pool and self.use_free_proxy:
            fp = self.scrape_free_proxy()
            if fp and (not exclude or fp not in exclude):
                return fp

        if not pool:
            return None

        if self.mode == "random":
            return random.choice(pool)

        with self._lock:
            chosen = pool[self._index % len(pool)]
            if self.mode == "round_robin":
                self._index += 1
            return chosen

    def get_requests_proxies(self, proxy_url: Optional[str]) -> Optional[Dict[str, str]]:
        return {"http": proxy_url, "https": proxy_url} if proxy_url else None

    # ── health tracking ──────────────────────────────────────────
    def report_failure(self, proxy_url: Optional[str], cooldown: int = 60):
        if not proxy_url:
            return
        _, acct_map = self._proxy_accounts()
        acct = acct_map.get(proxy_url)
        with self._lock:
            now = time.time()
            effective_cd = min(cooldown, 10) if is_rotating_proxy(proxy_url) else cooldown
            self._cooldowns[proxy_url] = now + effective_cd
            if acct:
                streak = self._account_streaks.get(acct, 0) + 1
                if streak >= ACCOUNT_FAIL_THRESHOLD:
                    self._account_cooldowns[acct] = now + ACCOUNT_COOLDOWN_SEC
                    self._account_streaks[acct] = 0
                else:
                    self._account_streaks[acct] = streak
            s = self._stats.setdefault(proxy_url, {"ok": 0, "fail": 0})
            s["fail"] += 1
            if self.mode == "failover":
                self._index += 1

    def report_success(self, proxy_url: Optional[str]):
        if not proxy_url:
            return
        _, acct_map = self._proxy_accounts()
        acct = acct_map.get(proxy_url)
        with self._lock:
            self._cooldowns.pop(proxy_url, None)
            if acct:
                self._account_streaks[acct] = 0
                self._account_cooldowns.pop(acct, None)
            s = self._stats.setdefault(proxy_url, {"ok": 0, "fail": 0})
            s["ok"] += 1

    def test_proxy(self, proxy_url: str, timeout: int = 10) -> Dict[str, Any]:
        url = normalize_proxy(proxy_url) or proxy_url.strip()
        start = time.time()
        use_cffi = self.http_client == "curl_cffi" and HAS_CURL_CFFI and cffi_requests is not None
        try:
            if use_cffi:
                r = cffi_requests.get(
                    "https://httpbin.org/ip",
                    proxies={"http": url, "https": url},
                    headers={"Connection": "close"},
                    impersonate="chrome",
                    timeout=timeout,
                )
            else:
                r = std_requests.get(
                    "https://httpbin.org/ip",
                    proxies={"http": url, "https": url},
                    headers={"Connection": "close"},
                    timeout=timeout,
                )
            ms = round((time.time() - start) * 1000)
            if r.status_code == 200:
                return {
                    "success": True,
                    "proxy": mask(url),
                    "ip": r.json().get("origin", "?"),
                    "latency_ms": ms,
                    "client": "curl_cffi" if use_cffi else "requests",
                }
            return {
                "success": False,
                "proxy": mask(url),
                "error": f"HTTP {r.status_code}",
                "latency_ms": ms,
            }
        except Exception as e:
            return {
                "success": False,
                "proxy": mask(url),
                "error": str(e)[:160],
                "latency_ms": round((time.time() - start) * 1000),
            }

    # ── UI payloads ──────────────────────────────────────────────
    def get_config(self) -> Dict[str, Any]:
        """Full editable config for the settings modal (excludes raw PROXY_URLS env secrets)."""
        self._maybe_reload()
        return {
            "enabled": self.enabled,
            "mode": self.mode,
            "http_client": self.http_client,
            "use_free_proxy": self.use_free_proxy,
            "fallback_direct": self.fallback_direct,
            "webshare_accounts": self.webshare_accounts,
            "env_proxies_count": len(self._env_proxies),
            "env_proxies_masked": [mask(p) for p in self._env_proxies],
        }

    def get_status(self) -> Dict[str, Any]:
        self._maybe_reload()
        now = time.time()
        return {
            "enabled": self.enabled,
            "mode": self.mode,
            "http_client": self.http_client,
            "has_curl_cffi": HAS_CURL_CFFI,
            "curl_cffi_error": CURL_CFFI_IMPORT_ERROR,
            "configured": len(self.configured_proxies()),
            "accounts": len(self.webshare_accounts),
            "env_proxies": len(self._env_proxies),
            "free_proxy_pool": len(self._free_proxy_pool),
            "free_proxies": list(self._free_proxy_pool),
            "active_pool": len(self.active_pool()) if self.is_active() else 0,
            "cooling_down": sum(1 for e in self._cooldowns.values() if e > now),
            "accounts_cooling_down": sum(1 for e in self._account_cooldowns.values() if e > now),
            "has_free_proxy_lib": HAS_FREE_PROXY,
            "free_proxy_error": FREE_PROXY_IMPORT_ERROR,
            "last_scrape_error": self.last_scrape_error,
        }


proxy_manager = ProxyManager()
