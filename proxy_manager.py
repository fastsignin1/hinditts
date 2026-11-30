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
from concurrent.futures import ThreadPoolExecutor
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
BANDWIDTH_EXHAUST_RATIO = 0.98
QUOTA_REFRESH_INTERVAL = 300
EXHAUST_RECHECK_COOLDOWN = 120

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


def parse_api_key_list(raw: str) -> List[Dict[str, str]]:
    """Parse WEBSHARE_API_KEYS env var: `key1,key2` or `email:key` / `email|key`."""
    entries: List[Dict[str, str]] = []
    seen: set = set()
    for token in re.split(r"[\n,\s]+", raw or ""):
        t = token.strip().strip("\"'")
        if not t or t.startswith("#"):
            continue
        email, key = "", t
        for sep in ("|", ":"):
            if sep in t:
                left, right = t.split(sep, 1)
                if "@" in left and right.strip():
                    email, key = left.strip(), right.strip()
                    break
        if key and key not in seen:
            seen.add(key)
            entries.append({"email": email, "api_key": key})
    return entries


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
        self._account_quotas: Dict[str, Dict[str, Any]] = {}
        self._resolved_api_accounts: Dict[str, Dict[str, Any]] = {}
        self._quota_recheck_at: Dict[str, float] = {}
        self._last_quota_refresh: float = 0.0
        self._quota_refresh_lock = threading.Lock()
        self._stats: Dict[str, Dict[str, int]] = {}
        self._free_proxy_pool: List[str] = []
        self._env_proxies: List[str] = []
        self._env_api_entries: List[Dict[str, str]] = []
        self.last_scrape_error: Optional[str] = None
        self.load_config()

    @staticmethod
    def _normalize_account(raw: Dict[str, Any], index: int) -> Optional[Dict[str, Any]]:
        if not isinstance(raw, dict):
            return None
        name = str(raw.get("name") or raw.get("email") or "").strip() or f"Webshare Account {index + 1}"
        plist = parse_proxy_list(raw.get("proxies") if "proxies" in raw else raw.get("proxy", []))
        api_key = str(raw.get("api_key") or raw.get("token") or "").strip()
        if not (plist or name or api_key):
            return None
        out: Dict[str, Any] = {"name": name, "proxies": plist}
        if api_key:
            out["api_key"] = api_key
        return out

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
        env_keys_raw = os.environ.get("WEBSHARE_API_KEYS") or os.environ.get("WEBSHARE_API_KEY") or ""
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
            self._env_api_entries = parse_api_key_list(env_keys_raw)

            if "webshare_accounts" in cfg:
                accts = []
                for i, a in enumerate(cfg.get("webshare_accounts", []) or []):
                    norm = self._normalize_account(a, len(accts))
                    if norm:
                        accts.append(norm)
                self.webshare_accounts = accts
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

    def update_config(self, data: Dict[str, Any], bg_refresh: bool = True):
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
                for a in data["webshare_accounts"] or []:
                    norm = self._normalize_account(a, len(accts))
                    if norm:
                        accts.append(norm)
                self.webshare_accounts = accts
            self._index = 0
            self._account_cooldowns.clear()
            self._account_streaks.clear()
            self.save_config()
            has_keys = any(a.get("api_key") for a in self.webshare_accounts) or bool(self._env_api_entries)
        if bg_refresh and has_keys:
            self.maybe_refresh_quotas_bg(interval_sec=0)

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
    def _tiered_proxy_accounts(self) -> Tuple[List[str], List[str], Dict[str, str], int]:
        """Return (primary_api_and_ui_proxies, env_fallback_proxies, proxy->account_key, exhausted_count)."""
        self._maybe_reload()
        seen: set = set()
        ui_proxies: List[str] = []
        env_proxies: List[str] = []
        acct_map: Dict[str, str] = {}
        exhausted_count = 0

        for i, a in enumerate(self.webshare_accounts):
            api_key = a.get("api_key") or ""
            q = self._account_quotas.get(api_key) if api_key else None
            if q and q.get("exhausted"):
                exhausted_count += 1
                continue
            plist = list(a.get("proxies", []))
            if not plist and api_key and api_key in self._resolved_api_accounts:
                plist = list(self._resolved_api_accounts[api_key].get("proxies", []))
            key = f"acct:{i}"
            for p in plist:
                if p not in seen:
                    seen.add(p)
                    ui_proxies.append(p)
                    acct_map[p] = key

        for j, entry in enumerate(self._env_api_entries):
            api_key = entry["api_key"]
            q = self._account_quotas.get(api_key)
            if q and q.get("exhausted"):
                exhausted_count += 1
                continue
            resolved = self._resolved_api_accounts.get(api_key) or {}
            key = f"envapi:{j}"
            for p in resolved.get("proxies", []):
                if p not in seen:
                    seen.add(p)
                    ui_proxies.append(p)
                    acct_map[p] = key

        for p in self._env_proxies:
            if p not in seen:
                seen.add(p)
                env_proxies.append(p)
                acct_map[p] = _env_account_key(p)

        return ui_proxies, env_proxies, acct_map, exhausted_count

    def _proxy_accounts(self) -> Tuple[List[str], Dict[str, str]]:
        """Ordered usable proxies (UI accounts first, then env fallback) and proxy -> account key."""
        ui_proxies, env_proxies, acct_map, _ = self._tiered_proxy_accounts()
        return ui_proxies + env_proxies, acct_map

    def configured_proxies(self) -> List[str]:
        proxies, _ = self._proxy_accounts()
        return proxies

    def _filter_cooldowns(self, pool: List[str], acct_map: Dict[str, str]) -> List[str]:
        now = time.time()
        ok = [
            p for p in pool
            if self._cooldowns.get(p, 0) <= now
            and self._account_cooldowns.get(acct_map.get(p, ""), 0) <= now
        ]
        if ok:
            return ok
        rotating = [p for p in pool if is_rotating_proxy(p)]
        if rotating:
            return rotating
        if pool:
            return sorted(pool, key=lambda p: self._cooldowns.get(p, 0))
        return []

    def _active_pool_with_accounts(
        self, include_env_fallback: bool = False
    ) -> Tuple[List[str], Dict[str, str], set]:
        """Active proxies; uses env fallback when UI accounts are absent/exhausted or on retry."""
        ui_proxies, env_proxies, acct_map, _ = self._tiered_proxy_accounts()
        env_set = set(env_proxies)

        # Primary tier: UI accounts with remaining bandwidth (if any exist)
        if ui_proxies:
            pool = list(ui_proxies)
            if include_env_fallback:
                pool.extend(env_proxies)
        else:
            # No UI accounts configured or all exhausted -> env fallback takes over automatically
            pool = list(env_proxies)

        if self.use_free_proxy:
            for p in self._free_proxy_pool:
                if p not in acct_map:
                    pool.append(p)
                    acct_map[p] = "free_proxy"

        return self._filter_cooldowns(pool, acct_map), acct_map, env_set

    def active_pool(self) -> List[str]:
        pool, _, _ = self._active_pool_with_accounts(include_env_fallback=False)
        return pool

    def is_active(self) -> bool:
        self._maybe_reload()
        return self.enabled and self.mode != "direct"

    def get_proxy_url(self, exclude: Optional[set] = None) -> Optional[str]:
        """Next proxy (UI accounts first, then env fallback on retries/exhaustion), or None for direct."""
        if not self.is_active():
            return None

        active, acct_map, env_set = self._active_pool_with_accounts(include_env_fallback=bool(exclude))
        if exclude:
            failed_accts = {acct_map[p] for p in exclude if p in acct_map}
            ui_active = [p for p in active if p not in env_set]
            env_active = [p for p in active if p in env_set]

            pool = [p for p in ui_active if p not in exclude and acct_map.get(p) not in failed_accts]
            if not pool:
                pool = [p for p in ui_active if p not in exclude]
            if not pool:
                pool = [p for p in env_active if p not in exclude and acct_map.get(p) not in failed_accts]
            if not pool:
                pool = [p for p in env_active if p not in exclude]
            if not pool:
                pool = [p for p in ui_active if is_rotating_proxy(p)]
            if not pool:
                pool = [p for p in env_active if is_rotating_proxy(p)]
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
    def _api_key_for_acct(self, acct: Optional[str]) -> str:
        if not acct:
            return ""
        if acct.startswith("acct:"):
            try:
                idx = int(acct.split(":", 1)[1])
                return (self.webshare_accounts[idx].get("api_key") or "").strip()
            except Exception:
                return ""
        if acct.startswith("envapi:"):
            try:
                idx = int(acct.split(":", 1)[1])
                return (self._env_api_entries[idx].get("api_key") or "").strip()
            except Exception:
                return ""
        return ""

    def _maybe_recheck_single_quota_bg(self, api_key: str) -> None:
        if not api_key:
            return
        now = time.time()
        with self._lock:
            if self._quota_recheck_at.get(api_key, 0) > now:
                return
            self._quota_recheck_at[api_key] = now + EXHAUST_RECHECK_COOLDOWN

        def _bg():
            try:
                _, _, q = self._fetch_webshare_account(api_key, False, False, True)
                if q is not None:
                    with self._lock:
                        self._account_quotas[api_key] = q
            except Exception:
                pass

        threading.Thread(target=_bg, daemon=True, name="ws-recheck").start()

    def report_failure(self, proxy_url: Optional[str], cooldown: int = 60):
        if not proxy_url:
            return
        _, acct_map = self._proxy_accounts()
        acct = acct_map.get(proxy_url)
        recheck_key = ""
        with self._lock:
            now = time.time()
            effective_cd = min(cooldown, 10) if is_rotating_proxy(proxy_url) else cooldown
            self._cooldowns[proxy_url] = now + effective_cd
            if acct:
                streak = self._account_streaks.get(acct, 0) + 1
                if streak >= ACCOUNT_FAIL_THRESHOLD:
                    self._account_cooldowns[acct] = now + ACCOUNT_COOLDOWN_SEC
                    self._account_streaks[acct] = 0
                    recheck_key = self._api_key_for_acct(acct)
                else:
                    self._account_streaks[acct] = streak
            s = self._stats.setdefault(proxy_url, {"ok": 0, "fail": 0})
            s["fail"] += 1
            if self.mode == "failover":
                self._index += 1
        if recheck_key:
            self._maybe_recheck_single_quota_bg(recheck_key)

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

    # ── Webshare API resolution & quota tracking ────────────────
    def _fetch_webshare_account(
        self,
        api_key: str,
        need_profile: bool = False,
        need_proxies: bool = False,
        fetch_quota: bool = True,
    ) -> Tuple[Optional[str], Optional[List[str]], Optional[Dict[str, Any]]]:
        """Resolve email, rotating proxy URL, and/or bandwidth quota from one Webshare API key."""
        headers = {"Authorization": f"Token {api_key}"}
        email: Optional[str] = None
        proxies: Optional[List[str]] = None
        quota: Optional[Dict[str, Any]] = dict(self._account_quotas.get(api_key) or {}) if fetch_quota else None

        if need_profile:
            try:
                pr = std_requests.get("https://proxy.webshare.io/api/v2/profile/", headers=headers, timeout=10)
                if pr.status_code == 200:
                    em = str((pr.json() or {}).get("email") or "").strip()
                    if em:
                        email = em
            except Exception:
                pass

        if need_proxies:
            try:
                cfg_r = std_requests.get("https://proxy.webshare.io/api/v2/proxy/config/", headers=headers, timeout=10)
                if cfg_r.status_code == 200:
                    cd = cfg_r.json() or {}
                    u, p = cd.get("username"), cd.get("password")
                    if u and p:
                        proxies = [f"http://{u}-rotate:{p}@p.webshare.io:80"]
                if not proxies:
                    lr = std_requests.get(
                        "https://proxy.webshare.io/api/v2/proxy/list/?mode=direct&page=1&page_size=10",
                        headers=headers,
                        timeout=10,
                    )
                    if lr.status_code == 200:
                        items = (lr.json() or {}).get("results") or []
                        found = [
                            f"http://{x['username']}:{x['password']}@{x['proxy_address']}:{x['port']}"
                            for x in items
                            if x.get("username") and x.get("password") and x.get("proxy_address") and x.get("port")
                        ]
                        if found:
                            proxies = found
            except Exception:
                pass

        if fetch_quota:
            assert quota is not None
            try:
                sub = std_requests.get("https://proxy.webshare.io/api/v2/subscription/", headers=headers, timeout=10)
                pl = std_requests.get("https://proxy.webshare.io/api/v2/subscription/plan/", headers=headers, timeout=10)
                st = std_requests.get("https://proxy.webshare.io/api/v2/stats/aggregate/", headers=headers, timeout=10)
                for resp in (sub, pl, st):
                    if resp.status_code != 200:
                        quota.update({"error": f"HTTP {resp.status_code}", "checked_at": int(time.time())})
                        return email, proxies, quota
                sj, pj, stj = sub.json(), pl.json(), st.json()
                res = (pj.get("results") or [{}])[0]
                limit_gb = float(res.get("bandwidth_limit") or 1.0)
                limit_mb = round(limit_gb * 1024.0, 1)
                used_mb = round(float(stj.get("bandwidth_total") or 0) / (1024 * 1024), 2)
                throttled = bool(sj.get("throttled"))
                exhausted = bool(throttled or (limit_mb > 0 and used_mb >= limit_mb * BANDWIDTH_EXHAUST_RATIO))
                pct = round(min(100.0, (used_mb / limit_mb) * 100.0), 1) if limit_mb > 0 else 0.0
                quota = {
                    "used_mb": used_mb,
                    "limit_mb": limit_mb,
                    "remaining_mb": round(max(0.0, limit_mb - used_mb), 2),
                    "pct": pct,
                    "throttled": throttled,
                    "exhausted": exhausted,
                    "reset_date": str(sj.get("end_date") or "")[:10],
                    "checked_at": int(time.time()),
                    "error": None,
                }
            except Exception as e:
                quota.update({"error": str(e)[:120], "checked_at": int(time.time())})

        return email, proxies, quota

    def resolve_missing_accounts(self) -> None:
        """Synchronously resolve proxy/email for any UI account that has an API key but no proxy URL."""
        self._maybe_reload()
        with self._lock:
            todo = []
            for a in self.webshare_accounts:
                k = (a.get("api_key") or "").strip()
                if not k:
                    continue
                need_p = not a.get("proxies")
                need_em = not a.get("name") or a.get("name", "").startswith("Webshare Account ")
                if need_p or need_em:
                    todo.append((k, need_em, need_p))
        if not todo:
            return
        fetched: Dict[str, Tuple[Optional[str], Optional[List[str]]]] = {}
        with ThreadPoolExecutor(max_workers=min(5, len(todo))) as ex:
            futs = {
                ex.submit(self._fetch_webshare_account, k, need_em, need_p, False): k
                for k, need_em, need_p in todo
            }
            for fut, k in futs.items():
                try:
                    em, prx, _ = fut.result()
                    fetched[k] = (em, prx)
                except Exception:
                    pass
        changed = False
        with self._lock:
            for a in self.webshare_accounts:
                k = (a.get("api_key") or "").strip()
                if k in fetched:
                    em, prx = fetched[k]
                    if em and (not a.get("name") or a["name"].startswith("Webshare Account ")):
                        a["name"] = em
                        changed = True
                    if prx and not a.get("proxies"):
                        a["proxies"] = prx
                        changed = True
                    if prx or em:
                        prev = dict(self._resolved_api_accounts.get(k) or {})
                        if em:
                            prev["email"] = em
                        if prx:
                            prev["proxies"] = prx
                        self._resolved_api_accounts[k] = prev
            if changed:
                self.save_config()

    def refresh_all_quotas(self) -> Dict[str, Dict[str, Any]]:
        """Resolve any missing emails/proxies and refresh bandwidth quotas for all UI + env API keys."""
        self._maybe_reload()
        tasks: Dict[str, Tuple[bool, bool, str]] = {}
        with self._lock:
            for a in self.webshare_accounts:
                k = (a.get("api_key") or "").strip()
                if not k:
                    continue
                need_em = not a.get("name") or a["name"].startswith("Webshare Account ")
                need_p = not a.get("proxies")
                prev = tasks.get(k)
                tasks[k] = (need_em or bool(prev and prev[0]), need_p or bool(prev and prev[1]), "")
            for entry in self._env_api_entries:
                k = entry["api_key"]
                cached = self._resolved_api_accounts.get(k) or {}
                known_email = entry.get("email") or cached.get("email") or ""
                need_em = not known_email
                need_p = not cached.get("proxies")
                prev = tasks.get(k)
                tasks[k] = (need_em or bool(prev and prev[0]), need_p or bool(prev and prev[1]), known_email)

        if not tasks:
            return {}

        out_quotas: Dict[str, Dict[str, Any]] = {}
        out_res: Dict[str, Tuple[Optional[str], Optional[List[str]], str]] = {}
        with ThreadPoolExecutor(max_workers=min(5, len(tasks))) as ex:
            futs = {
                ex.submit(self._fetch_webshare_account, k, need_em, need_p, True): (k, preset_em)
                for k, (need_em, need_p, preset_em) in tasks.items()
            }
            for fut, (k, preset_em) in futs.items():
                try:
                    em, prx, q = fut.result()
                    if q is not None:
                        out_quotas[k] = q
                    out_res[k] = (em or preset_em or None, prx, preset_em)
                except Exception as e:
                    out_quotas[k] = {"error": str(e)[:120], "checked_at": int(time.time())}

        changed_ui = False
        with self._lock:
            self._account_quotas.update(out_quotas)
            for k, (em, prx, _) in out_res.items():
                prev = dict(self._resolved_api_accounts.get(k) or {})
                if em:
                    prev["email"] = em
                if prx:
                    prev["proxies"] = prx
                if prev:
                    self._resolved_api_accounts[k] = prev
            for a in self.webshare_accounts:
                k = (a.get("api_key") or "").strip()
                if k in out_res:
                    em, prx, _ = out_res[k]
                    if em and (not a.get("name") or a["name"].startswith("Webshare Account ")):
                        a["name"] = em
                        changed_ui = True
                    if prx and not a.get("proxies"):
                        a["proxies"] = prx
                        changed_ui = True
            if changed_ui:
                self.save_config()
            self._last_quota_refresh = time.time()
        return out_quotas

    def maybe_refresh_quotas_bg(self, interval_sec: int = QUOTA_REFRESH_INTERVAL) -> None:
        """Kick off a non-blocking resolution/quota refresh if interval elapsed and any API key exists."""
        with self._lock:
            has_keys = any(a.get("api_key") for a in self.webshare_accounts) or bool(self._env_api_entries)
            due = (time.time() - self._last_quota_refresh) >= interval_sec
        if not has_keys or not due:
            return
        if not self._quota_refresh_lock.acquire(blocking=False):
            return

        def _bg():
            try:
                self.refresh_all_quotas()
            finally:
                self._quota_refresh_lock.release()

        threading.Thread(target=_bg, daemon=True, name="ws-quota").start()

    # ── UI payloads ──────────────────────────────────────────────
    def get_config(self) -> Dict[str, Any]:
        """Full editable config for settings modal (never exposes raw env API keys or env proxy creds)."""
        self._maybe_reload()
        accts = []
        for a in self.webshare_accounts:
            key = a.get("api_key", "")
            plist = list(a.get("proxies", []))
            if not plist and key and key in self._resolved_api_accounts:
                plist = list(self._resolved_api_accounts[key].get("proxies", []))
            item: Dict[str, Any] = {
                "name": a.get("name", ""),
                "proxies": plist,
                "api_key": key,
            }
            if key and key in self._account_quotas:
                item["quota"] = dict(self._account_quotas[key])
            accts.append(item)

        env_api_accounts = []
        for i, entry in enumerate(self._env_api_entries):
            k = entry["api_key"]
            res = self._resolved_api_accounts.get(k) or {}
            email = entry.get("email") or res.get("email") or f"Env API Account {i + 1}"
            prx = res.get("proxies") or []
            env_item: Dict[str, Any] = {
                "email": email,
                "proxies_masked": [mask(p) for p in prx],
                "resolved": bool(prx),
            }
            if k in self._account_quotas:
                env_item["quota"] = dict(self._account_quotas[k])
            env_api_accounts.append(env_item)

        return {
            "enabled": self.enabled,
            "mode": self.mode,
            "http_client": self.http_client,
            "use_free_proxy": self.use_free_proxy,
            "fallback_direct": self.fallback_direct,
            "webshare_accounts": accts,
            "env_api_count": len(self._env_api_entries),
            "env_api_accounts": env_api_accounts,
            "env_proxies_count": len(self._env_proxies),
            "env_proxies_masked": [mask(p) for p in self._env_proxies],
        }

    def get_status(self) -> Dict[str, Any]:
        self._maybe_reload()
        now = time.time()
        ui_proxies, env_proxies, _, exhausted_count = self._tiered_proxy_accounts()
        ui_keys = sum(1 for a in self.webshare_accounts if a.get("api_key"))
        return {
            "enabled": self.enabled,
            "mode": self.mode,
            "http_client": self.http_client,
            "has_curl_cffi": HAS_CURL_CFFI,
            "curl_cffi_error": CURL_CFFI_IMPORT_ERROR,
            "configured": len(ui_proxies) + len(env_proxies),
            "accounts": len(self.webshare_accounts),
            "env_api_accounts": len(self._env_api_entries),
            "exhausted_accounts": exhausted_count,
            "api_keys_configured": ui_keys + len(self._env_api_entries),
            "env_proxies": len(self._env_proxies),
            "env_fallback_active": bool(env_proxies) and not bool(ui_proxies),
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
