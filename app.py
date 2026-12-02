"""
Hindi Audio Generator - persistent, resumable, global shared job queue.

Design notes:
  * Single shared Jobs list across all visitors (refreshed/new tabs start with a fresh form,
    while every user can view, watch, pause, resume, retry, play, download, or delete jobs).
  * Stored files list is derived directly from finished jobs, so Jobs and Stored never disagree.
  * MP3s live on disk as data/audio/<job_id>.mp3 (always unique, ASCII-safe, zero race condition);
    download filenames use ASCII-safe sanitized names with sequential _1, _2, _3... suffixes.
  * Job state + partial audio progress are saved to disk (data/jobs_state.json) so Retry resumes
    from the last finished audio chunk after errors or restarts.
  * Run with a SINGLE gunicorn worker (-w 1): job state lives in this process.
"""
from __future__ import annotations

import codecs
from concurrent.futures import ThreadPoolExecutor
import hmac
import json
import logging
import os
import random
import re
import sys
import threading
import time
import traceback
import unicodedata
import urllib.parse
import uuid

import requests
from flask import Flask, jsonify, render_template, request, send_from_directory

from proxy_manager import (
    HAS_CURL_CFFI,
    HAS_FREE_PROXY,
    cffi_requests,
    mask,
    proxy_manager,
)

try:
    from charset_normalizer import from_bytes as _cn_from_bytes
except Exception:
    _cn_from_bytes = None

try:
    import asyncio
    import edge_tts
    HAS_EDGE_TTS = True
    EDGE_TTS_IMPORT_ERROR = None
except Exception as exc:
    asyncio = None
    edge_tts = None
    HAS_EDGE_TTS = False
    EDGE_TTS_IMPORT_ERROR = f"{type(exc).__name__}: {exc}"

logging.basicConfig(level=logging.INFO, format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("hindi-audio")


def _env_int(name: str, default: int) -> int:
    try:
        return int(os.environ.get(name, default))
    except (TypeError, ValueError):
        return default


def _env_float(name: str, default: float) -> float:
    try:
        return float(os.environ.get(name, default))
    except (TypeError, ValueError):
        return default


app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 10 * 1024 * 1024  # 10 MB per request
# Raise Werkzeug 3.1's 500 kB form field limit so large non-ASCII text pastes cleanly
app.config["MAX_FORM_MEMORY_SIZE"] = 8 * 1024 * 1024

BASE_DIR = os.path.abspath(os.path.dirname(__file__))
DATA_DIR = os.environ.get("DATA_DIR") or os.path.join(BASE_DIR, "data")
AUDIO_DIR = os.path.join(DATA_DIR, "audio")
TEXT_DIR = os.path.join(DATA_DIR, "text")
STATE_FILE = os.path.join(DATA_DIR, "jobs_state.json")
for _d in (AUDIO_DIR, TEXT_DIR):
    os.makedirs(_d, exist_ok=True)

# ── Tuning knobs ─────────────────────────────────────────────────────────────
MAX_INPUT_CHARS = _env_int("MAX_INPUT_CHARS", 1_000_000)
MAX_FILES_PER_UPLOAD = 25
MAX_TRANSLATE_CHARS = 2000
MAX_TTS_CHARS = 180
MAX_EDGE_TTS_CHARS = 1200  # ~3,600 UTF-8 bytes in Hindi, safely under edge-tts's 4,096-byte internal split
EDGE_VOICES = {
    "madhur": "hi-IN-MadhurNeural",
    "swara": "hi-IN-SwaraNeural",
}
DEFAULT_EDGE_VOICE = "madhur"
VALID_TTS_ENGINES = ("edge_first", "google")
REQUEST_DELAY_TTS = 0.20
REQUEST_DELAY_TRANS = 0.30
GLOBAL_MIN_INTERVAL = _env_float("GLOBAL_MIN_INTERVAL", 0.10)  # global spacing across concurrent jobs
MAX_RETRIES = 4
PROXY_ATTEMPTS = _env_int("PROXY_ATTEMPTS", 10)
BACKOFF_BASE = 1.5
BACKOFF_MAX = 20
JOB_TTL_SECONDS = _env_int("JOB_TTL_HOURS", 24) * 3600
MAX_WORKERS = _env_int("MAX_WORKERS", 4)
MAX_ACTIVE_JOBS = _env_int("MAX_ACTIVE_JOBS", 16)

VALID_MODES = ("auto", "en_to_hi", "translate_to_hi", "hi_direct")

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
        "(KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36"
    ),
    "Referer": "https://translate.google.com/",
    "Connection": "close",
}
CFFI_HEADERS = {"Referer": "https://translate.google.com/", "Connection": "close"}

RUNNING_STATUSES = ("queued", "translating", "synthesizing")
ACTIVE_STATUSES = RUNNING_STATUSES + ("paused",)

# ── Job store ────────────────────────────────────────────────────────────────
JOBS: dict[str, dict] = {}
JOB_CONTROLS: dict[str, dict] = {}
JOBS_LOCK = threading.RLock()
JOB_EXECUTOR = ThreadPoolExecutor(max_workers=MAX_WORKERS, thread_name_prefix="tts-job")
_SAVE_LOCK = threading.Lock()
_DIRTY = threading.Event()


class JobCancelledError(Exception):
    """Raised inside worker threads when a job is stopped or deleted."""


class UpstreamError(RuntimeError):
    pass


class QueueFullError(RuntimeError):
    pass


# ── Files & persistence ──────────────────────────────────────────────────────

def _audio_path(job: dict, tmp: bool = False) -> str:
    return os.path.join(AUDIO_DIR, job["file"] + (".tmp" if tmp else ""))


def _text_path(job_id: str, kind: str) -> str:
    return os.path.join(TEXT_DIR, f"{job_id}.{kind}.txt")


def _write_text(job_id: str, kind: str, text: str) -> None:
    path = _text_path(job_id, kind)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="") as f:
        f.write(text)
    os.replace(tmp, path)


def _read_text(job_id: str, kind: str) -> str | None:
    try:
        with open(_text_path(job_id, kind), "r", encoding="utf-8") as f:
            return f.read()
    except OSError:
        return None


def _remove_quiet(path: str) -> None:
    try:
        if os.path.isfile(path):
            os.remove(path)
    except OSError:
        pass


def _remove_job_files(job_id: str) -> None:
    for name in (f"{job_id}.mp3", f"{job_id}.mp3.tmp"):
        _remove_quiet(os.path.join(AUDIO_DIR, name))
    for kind in ("in", "hi"):
        _remove_quiet(_text_path(job_id, kind))
        _remove_quiet(_text_path(job_id, kind) + ".tmp")


def _save_state() -> None:
    with JOBS_LOCK:
        snapshot = [dict(j) for j in JOBS.values()]
        _DIRTY.clear()
    try:
        data = json.dumps({"version": 2, "jobs": snapshot}, ensure_ascii=False)
        with _SAVE_LOCK:
            tmp = STATE_FILE + ".tmp"
            with open(tmp, "w", encoding="utf-8") as f:
                f.write(data)
            os.replace(tmp, STATE_FILE)
    except Exception as e:
        log.warning("Could not save job state: %s", e)
        _DIRTY.set()


def _load_state() -> None:
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except FileNotFoundError:
        return
    except Exception as e:
        log.warning("Could not read %s: %s", STATE_FILE, e)
        return

    now = time.time()
    restored = interrupted = 0
    with JOBS_LOCK:
        for j in data.get("jobs", []):
            if not isinstance(j, dict) or not re.fullmatch(r"[0-9a-f]{8,32}", str(j.get("job_id", ""))):
                continue
            j.setdefault("output_type", "audio")
            if j["output_type"] != "text_only" and not j.get("file"):
                continue
            if not j.get("text_filename"):
                base = str(j.get("filename") or f"novel_{j['job_id']}").rsplit(".", 1)[0]
                j["text_filename"] = f"{base}_hi.txt"
            if j.get("status") in ACTIVE_STATUSES:
                j.update(
                    status="error",
                    updated_at=now,
                    message="Interrupted by a server restart. Press Retry to continue.",
                )
                interrupted += 1
            JOBS[j["job_id"]] = j
            restored += 1
    if restored:
        log.info("Restored %d job(s) from disk (%d interrupted).", restored, interrupted)
    _save_state()


# ── Background maintenance ───────────────────────────────────────────────────

def _job_artifact_exists(job: dict) -> bool:
    if job.get("output_type") == "text_only":
        return os.path.isfile(_text_path(job["job_id"], "hi"))
    return bool(job.get("file")) and os.path.isfile(_audio_path(job))


def _drop_job(job_id: str) -> None:
    with JOBS_LOCK:
        JOBS.pop(job_id, None)
        ctrl = JOB_CONTROLS.pop(job_id, None)
    if ctrl:
        ctrl["cancel"].set()
        ctrl["pause"].set()
    _remove_job_files(job_id)
    _save_state()


def _expire_jobs() -> None:
    cutoff = time.time() - JOB_TTL_SECONDS
    with JOBS_LOCK:
        stale = [
            jid for jid, j in JOBS.items()
            if j.get("status") in ("done", "error") and j.get("updated_at", 0) < cutoff
        ]
        missing = [
            jid for jid, j in JOBS.items()
            if j.get("status") == "done" and not _job_artifact_exists(j)
        ]
    for jid in set(stale) | set(missing):
        _drop_job(jid)


def _sweep_orphans() -> None:
    """Delete files belonging to no known job (older than 2 min to avoid racing new jobs)."""
    with JOBS_LOCK:
        known = set(JOBS.keys())
    cutoff = time.time() - 120
    for folder in (AUDIO_DIR, TEXT_DIR):
        try:
            names = os.listdir(folder)
        except OSError:
            continue
        for name in names:
            jid = name.split(".", 1)[0]
            if jid in known:
                continue
            path = os.path.join(folder, name)
            try:
                if os.path.isfile(path) and os.path.getmtime(path) < cutoff:
                    os.remove(path)
            except OSError:
                pass


def _janitor_loop() -> None:
    ticks = 0
    while True:
        time.sleep(5)
        ticks += 1
        try:
            if _DIRTY.is_set():
                _save_state()
            if ticks % 12 == 0:
                _expire_jobs()
            if ticks % 60 == 0:
                _sweep_orphans()
            proxy_manager.maybe_refresh_quotas_bg()
        except Exception:
            log.warning("janitor error:\n%s", traceback.format_exc())


_STARTED = False
_START_LOCK = threading.Lock()


def _ensure_started() -> None:
    """Lazy start on first request."""
    global _STARTED
    if _STARTED:
        return
    with _START_LOCK:
        if _STARTED:
            return
        _load_state()
        _sweep_orphans()
        threading.Thread(target=_janitor_loop, daemon=True, name="janitor").start()
        proxy_manager.maybe_refresh_quotas_bg(interval_sec=0)
        _STARTED = True


# ── Job helpers ──────────────────────────────────────────────────────────────

def _set_job(job_id: str, **updates) -> None:
    updates["updated_at"] = time.time()
    with JOBS_LOCK:
        job = JOBS.get(job_id)
        if not job:
            return
        # A worker finishing an in-flight chunk must not flip a paused job back to running.
        if job.get("status") == "paused":
            if updates.get("status") in RUNNING_STATUSES:
                job["paused_from"] = updates.pop("status")
            if "message" in updates:
                updates["message"] = "Paused \u2014 " + str(updates["message"])
        job.update(updates)
    _DIRTY.set()


def _sleep_ctl(seconds: float, job_id: str | None) -> None:
    """Sleep in short slices so pause/cancel are honoured promptly."""
    end = time.monotonic() + seconds
    while True:
        _check_job_control(job_id)
        left = end - time.monotonic()
        if left <= 0:
            return
        time.sleep(min(0.2, left))


def _check_job_control(job_id: str | None) -> None:
    """Block while paused; raise JobCancelledError if cancelled/deleted."""
    if not job_id:
        return
    with JOBS_LOCK:
        ctrl = JOB_CONTROLS.get(job_id)
        exists = job_id in JOBS
    if not ctrl or not exists or ctrl["cancel"].is_set():
        raise JobCancelledError("Job cancelled.")
    while not ctrl["pause"].is_set():
        if ctrl["cancel"].is_set():
            raise JobCancelledError("Job cancelled.")
        time.sleep(0.2)
    if ctrl["cancel"].is_set():
        raise JobCancelledError("Job cancelled.")


_PACE_LOCK = threading.Lock()
_next_slot = 0.0


def _pace() -> None:
    """Global rate limit across concurrent jobs to avoid bursts that trigger Google HTTP 429."""
    global _next_slot
    with _PACE_LOCK:
        now = time.monotonic()
        wait = max(0.0, _next_slot - now)
        _next_slot = max(now, _next_slot) + GLOBAL_MIN_INTERVAL
    if wait:
        time.sleep(wait)


# ── Naming (ASCII-safe download names with sequential _1, _2, _3...) ──────────

_WIN_RESERVED = frozenset({
    "CON", "PRN", "AUX", "NUL",
    *(f"COM{i}" for i in range(1, 10)),
    *(f"LPT{i}" for i in range(1, 10)),
})


def _build_download_name(custom_name: str, job_id: str, output_type: str = "audio") -> tuple[str, str, str]:
    """
    Build ASCII-safe download filenames (name.mp3 + name_hi.txt, or name_hi.txt for text_only)
    plus a readable display title. Falls back to novel_<job_id> if no ASCII slug remains.
    """
    raw = re.split(r"[/\\]", (custom_name or "").strip())[-1]
    raw = re.sub(r"[\x00-\x1f\x7f]+", "", raw).strip()
    for ext in (".mp3", ".txt"):
        if raw.lower().endswith(ext):
            raw = raw[:-len(ext)].strip()

    display_title = re.sub(r'[<>:"/\\|?*]+', "", raw).strip()[:80]

    ascii_norm = unicodedata.normalize("NFKD", raw).encode("ascii", "ignore").decode("ascii")
    ascii_clean = re.sub(r"[^A-Za-z0-9 _-]+", "", ascii_norm).strip()
    slug = re.sub(r"[\s_]+", "_", ascii_clean)[:52].strip("._-")

    if not slug:
        slug = f"novel_{job_id}"
        if not display_title:
            display_title = f"Job {job_id[:6]}"
    elif slug.upper() in _WIN_RESERVED:
        slug = f"audio_{slug}"

    taken = (
        {str(j.get("filename", "")).lower() for j in JOBS.values()}
        | {str(j.get("text_filename", "")).lower() for j in JOBS.values()}
    )

    def _pair(suffix: str) -> tuple[str, str]:
        stem = f"{slug}{suffix}"
        txt_name = f"{stem}_hi.txt"
        main_name = txt_name if output_type == "text_only" else f"{stem}.mp3"
        return main_name, txt_name

    cand, tcand = _pair("")
    if cand.lower() not in taken and tcand.lower() not in taken:
        return cand, tcand, display_title or slug

    counter = 1
    while True:
        cand_n, tcand_n = _pair(f"_{counter}")
        if cand_n.lower() not in taken and tcand_n.lower() not in taken:
            return cand_n, tcand_n, f"{display_title or slug}_{counter}"
        counter += 1


def _decode_txt_bytes(raw: bytes) -> str:
    """Decode uploaded .txt: UTF-8/16 (BOM or not), then legacy encodings (GBK/Big5/CP1252)."""
    if not raw:
        return ""
    if raw.startswith(codecs.BOM_UTF8):
        text = raw.decode("utf-8-sig", errors="replace")
    elif raw.startswith((codecs.BOM_UTF16_LE, codecs.BOM_UTF16_BE)):
        text = raw.decode("utf-16", errors="replace")
    else:
        if b"\x00" in raw[:4096]:
            raise ValueError("File appears to be binary, not a plain text (.txt) file.")
        try:
            text = raw.decode("utf-8")
        except UnicodeDecodeError:
            text = None
            if _cn_from_bytes is not None:
                try:
                    best = _cn_from_bytes(raw).best()
                    if best is not None:
                        text = str(best)
                except Exception:
                    text = None
            if text is None:
                try:
                    text = raw.decode("cp1252")
                except UnicodeDecodeError:
                    text = raw.decode("latin-1")
    text = text.replace("\r\n", "\n").replace("\r", "\n").replace("\x00", "")
    return text.lstrip("\ufeff")


# ── Text splitting ───────────────────────────────────────────────────────────

def is_mostly_hindi(text: str) -> bool:
    """True when Devanagari is > 45% of letters (and > 5 chars)."""
    hindi = len(re.findall(r"[\u0900-\u097f]", text))
    if hindi <= 5:
        return False
    letters = len(re.findall(r"[^\W\d_]", text))
    return (hindi / max(letters, 1)) > 0.45


def _hard_wrap(s: str, max_chars: int) -> list[str]:
    """Cut an over-long run at the best nearby break instead of mid-word."""
    out = []
    while len(s) > max_chars:
        window = s[:max_chars]
        cut = max(
            window.rfind(" "), window.rfind("\u3000"), window.rfind("，"),
            window.rfind("、"), window.rfind(","), window.rfind(";"),
        )
        if cut < max_chars // 2:
            cut = max_chars
        else:
            cut += 1
        out.append(s[:cut].strip())
        s = s[cut:]
    if s.strip():
        out.append(s.strip())
    return [x for x in out if x]


_SENT_SPLIT = re.compile(r"(?<=[!?\u0964\u0965\u3002\uff01\uff1f])\s*|(?<=\.)(?=\s)\s*|\n+")


def split_for_translate(text: str, max_chars: int = MAX_TRANSLATE_CHARS) -> list[str]:
    sentences = [s.strip() for s in _SENT_SPLIT.split(text.strip()) if s and s.strip()]
    chunks: list[str] = []
    current = ""
    for s in sentences:
        if len(s) > max_chars:
            if current:
                chunks.append(current)
                current = ""
            chunks.extend(_hard_wrap(s, max_chars))
        elif len(current) + len(s) + 1 <= max_chars:
            current = (current + " " + s).strip()
        else:
            chunks.append(current)
            current = s
    if current:
        chunks.append(current)
    return chunks


_TTS_SPLIT = re.compile(r"((?:[\u0964\u0965!?\n\u3002\uff01\uff1f]|(?<!\d)\.(?!\d))+)")


def split_for_tts(text: str, max_chars: int = MAX_TTS_CHARS) -> list[str]:
    """Split Hindi text into <= max_chars chunks: sentence ends -> clause marks -> spaces."""
    if not text:
        return []
    raw = _TTS_SPLIT.split(text)
    sentences = []
    for i in range(0, len(raw) - 1, 2):
        joined = (raw[i] + raw[i + 1]).strip()
        if joined:
            sentences.append(joined)
    if len(raw) % 2 == 1 and raw[-1].strip():
        sentences.append(raw[-1].strip())

    chunks: list[str] = []
    current = ""
    for s in sentences:
        if len(s) > max_chars:
            for c in re.split(r"([,;:\u2014\u2013\s]+)", s):
                if not c:
                    continue
                if len(current) + len(c) <= max_chars:
                    current += c
                else:
                    if current.strip():
                        chunks.append(current.strip())
                    if len(c) > max_chars:
                        chunks.extend(_hard_wrap(c, max_chars))
                        current = ""
                    else:
                        current = c
        elif len(current) + len(s) + 1 <= max_chars:
            current = (current + " " + s).strip() if current else s
        else:
            if current.strip():
                chunks.append(current.strip())
            current = s
    if current.strip():
        chunks.append(current.strip())
    return [c for c in chunks if c.strip()]


def _speakable(chunk: str) -> bool:
    """Skip punctuation-only chunks like '***', '---', '...'."""
    return any(ch.isalnum() for ch in chunk)


# ── HTTP layer (proxy-aware, requests or curl_cffi) ──────────────────────────

def _do_http(method: str, url: str, proxy: str | None, **kw):
    proxies = proxy_manager.get_requests_proxies(proxy)
    use_cffi = proxy_manager.http_client == "curl_cffi" and HAS_CURL_CFFI and cffi_requests is not None
    if use_cffi:
        return cffi_requests.request(
            method, url, headers=CFFI_HEADERS, proxies=proxies,
            impersonate="chrome", timeout=20 if proxy else 15, **kw,
        )
    return requests.request(
        method, url, headers=HEADERS, proxies=proxies,
        timeout=(8, 20) if proxy else (8, 15), **kw,
    )


def _request(method: str, url: str, validator=None, job_id: str | None = None, **kw):
    """HTTP call with account-aware proxy rotation, health reporting, global pacing and backoff."""
    tried: set = set()
    last_err = "unknown error"
    last_proxy_err = None
    proxied = proxy_manager.is_active()
    attempts = PROXY_ATTEMPTS if proxied else MAX_RETRIES

    for i in range(attempts):
        _check_job_control(job_id)
        proxy = proxy_manager.get_proxy_url(exclude=tried)
        if proxied and proxy is None:
            if not proxy_manager.fallback_direct:
                raise UpstreamError(f"No usable proxy available (last error: {last_err})")
            break

        label = mask(proxy)
        retry_after = 0.0
        _pace()
        try:
            r = _do_http(method, url, proxy, **kw)
            if r.status_code == 200 and (validator is None or validator(r)):
                proxy_manager.report_success(proxy)
                return r
            if r.status_code == 200:
                last_err = f"Invalid/blocked response via {label}"
            else:
                last_err = f"HTTP {r.status_code} via {label}"
                if r.status_code == 429:
                    try:
                        retry_after = min(float(r.headers.get("Retry-After", 0)), BACKOFF_MAX)
                    except (TypeError, ValueError):
                        pass
        except JobCancelledError:
            raise
        except Exception as e:
            last_err = f"{type(e).__name__} via {label}: {str(e)[:120]}"

        log.warning("attempt %d/%d failed: %s", i + 1, attempts, last_err)
        if proxy:
            last_proxy_err = last_err
            tried.add(proxy)
            proxy_manager.report_failure(proxy)
        if i < attempts - 1:
            base = 0.6 if proxy else BACKOFF_BASE
            delay = min(max(retry_after, base * (2 ** min(i, 4))), BACKOFF_MAX) * random.uniform(0.8, 1.2)
            _sleep_ctl(delay, job_id)

    if proxied and proxy_manager.fallback_direct:
        _check_job_control(job_id)
        _pace()
        try:
            r = _do_http(method, url, None, **kw)
            if r.status_code == 200 and (validator is None or validator(r)):
                return r
            direct_err = "Invalid/blocked response via direct" if r.status_code == 200 else f"HTTP {r.status_code} via direct"
        except JobCancelledError:
            raise
        except Exception as e:
            direct_err = f"{type(e).__name__} via direct: {str(e)[:120]}"
        log.warning("direct fallback failed: %s", direct_err)
        if last_proxy_err:
            raise UpstreamError(f"{last_proxy_err} (direct fallback: {direct_err})")
        raise UpstreamError(direct_err)

    raise UpstreamError(last_err)


# ── Translation (auto-detect any source language -> Hindi) ───────────────────

def _clients5_translate(chunk: str, job_id: str | None = None) -> str:
    r = _request(
        "POST",
        "https://clients5.google.com/translate_a/t?client=dict-chrome-ex",
        data={"sl": "auto", "tl": "hi", "q": chunk},
        job_id=job_id,
    )
    data = r.json()
    if isinstance(data, list) and data:
        first = data[0]
        if isinstance(first, list) and first and isinstance(first[0], str):
            return first[0]
        if isinstance(first, str):
            return " ".join(x for x in data if isinstance(x, str))
    raise UpstreamError("Unrecognised clients5 response")


def _gtx_translate(chunk: str, job_id: str | None = None) -> str:
    r = _request(
        "POST",
        "https://translate.googleapis.com/translate_a/single?client=gtx&sl=auto&tl=hi&dt=t",
        data={"q": chunk},
        job_id=job_id,
    )
    data = r.json()
    text = "".join(seg[0] for seg in (data[0] or []) if seg and seg[0])
    if not text:
        raise UpstreamError("Empty translation returned")
    return text


def _looks_truncated(src: str, out: str) -> bool:
    """clients5 sometimes returns only the first sentence of a multi-sentence chunk."""
    cjk = len(re.findall(r"[\u3040-\u30ff\u3400-\u9fff\uac00-\ud7af]", src))
    if cjk > len(src) * 0.3 or len(src) < 200:
        return False
    return len(out) < len(src) * 0.25


def _translate_chunk(chunk: str, job_id: str | None = None) -> str:
    try:
        out = _clients5_translate(chunk, job_id=job_id)
        if not _looks_truncated(chunk, out):
            return out
        log.warning("clients5 result looks truncated; retrying with gtx")
    except JobCancelledError:
        raise
    except Exception as e:
        log.warning("clients5 translate failed (%s); trying gtx", e)
    return _gtx_translate(chunk, job_id=job_id)


def translate_text(source_text: str, job_id: str) -> str:
    parts = split_for_translate(source_text)
    total = len(parts)
    translated = []
    for n, chunk in enumerate(parts, 1):
        _check_job_control(job_id)
        _set_job(
            job_id,
            status="translating",
            done_parts=n - 1,
            total_parts=total,
            message=f"Translating to Hindi ({n - 1}/{total})\u2026",
        )
        try:
            translated.append(_translate_chunk(chunk, job_id=job_id))
        except JobCancelledError:
            raise
        except Exception as e:
            raise UpstreamError(f"Translation failed on part {n}/{total}: {e}") from e
        _set_job(job_id, done_parts=n, message=f"Translating to Hindi ({n}/{total})\u2026")
        _sleep_ctl(REQUEST_DELAY_TRANS, job_id)
    return "\n".join(translated)


# ── TTS ──────────────────────────────────────────────────────────────────────

def _is_valid_tts(resp) -> bool:
    if not resp.content or len(resp.content) <= 50:
        return False
    ct = (resp.headers.get("Content-Type") or "").lower()
    if ct and not (ct.startswith("audio") or "octet-stream" in ct):
        return False
    head = resp.content[:20].lstrip().lower()
    return not head.startswith((b"<!doctype", b"<html", b"{"))


def _fetch_tts_chunk(chunk: str, job_id: str | None = None) -> bytes:
    url = "https://translate.google.com/translate_tts?ie=UTF-8&tl=hi&client=tw-ob&q=" + urllib.parse.quote(chunk)
    return _request("GET", url, validator=_is_valid_tts, job_id=job_id).content


async def _edge_synth_once(chunk: str, voice_id: str, proxy_url: str | None) -> bytes:
    kwargs: dict = {"connect_timeout": 10, "receive_timeout": 35, "max_retries": 0}
    if proxy_url:
        kwargs["proxy"] = proxy_url
    comm = edge_tts.Communicate(chunk, voice_id, **kwargs)
    buf = bytearray()
    async for msg in comm.stream():
        if msg.get("type") == "audio":
            buf.extend(msg["data"])
    data = bytes(buf)
    if len(data) <= 50:
        raise UpstreamError("Edge TTS returned empty audio")
    return data


def _fetch_edge_tts_chunk(chunk: str, voice_id: str, job_id: str | None = None) -> bytes:
    if not HAS_EDGE_TTS or edge_tts is None or asyncio is None:
        raise UpstreamError(EDGE_TTS_IMPORT_ERROR or "edge-tts is not installed")
    candidates: list[str | None] = []
    if proxy_manager.is_active():
        tried: set[str] = set()
        for _ in range(3):
            p = proxy_manager.get_proxy_url(exclude=tried)
            if p and p not in tried:
                tried.add(p)
                candidates.append(p)
        if proxy_manager.fallback_direct or not candidates:
            candidates.append(None)
    else:
        candidates.append(None)

    last_err = "unknown error"
    for p in candidates:
        _check_job_control(job_id)
        _pace()
        label = mask(p)
        try:
            data = asyncio.run(asyncio.wait_for(_edge_synth_once(chunk, voice_id, p), timeout=45))
            if p:
                proxy_manager.report_success(p)
            return data
        except JobCancelledError:
            raise
        except Exception as exc:
            # Do not penalize proxy cooldowns on Microsoft Edge failures so Google fallback stays full strength.
            last_err = f"{type(exc).__name__} via {label}: {str(exc)[:140]}"
            log.warning("Edge TTS attempt failed (%s)", last_err)
    raise UpstreamError(last_err)


def _fetch_google_tts_block(block: str, job_id: str | None = None) -> bytes:
    """Synthesize a block via Google TTS (splitting >180-char Edge blocks into <=180-char chunks)."""
    subchunks = [c for c in split_for_tts(block, MAX_TTS_CHARS) if _speakable(c)]
    if not subchunks:
        return b""
    out = bytearray()
    for idx, sub in enumerate(subchunks):
        _check_job_control(job_id)
        out.extend(_fetch_tts_chunk(sub, job_id=job_id))
        if idx < len(subchunks) - 1:
            _sleep_ctl(REQUEST_DELAY_TTS, job_id)
    return bytes(out)


def synthesize_chunks(
    chunks: list[str],
    tmp_path: str,
    job_id: str,
    start: int,
    start_bytes: int,
    use_edge: bool = False,
    voice_key: str = DEFAULT_EDGE_VOICE,
) -> None:
    """Append audio for chunks[start:] to tmp_path. Progress is checkpointed so Retry can resume."""
    total = len(chunks)
    voice_id = EDGE_VOICES.get(voice_key, EDGE_VOICES[DEFAULT_EDGE_VOICE])
    voice_label = voice_key.capitalize()
    edge_consec_fail = 0

    with open(tmp_path, "r+b" if start > 0 else "wb") as f:
        if start > 0:
            f.truncate(start_bytes)
            f.seek(start_bytes)
        for n in range(start, total):
            _check_job_control(job_id)
            try_edge = use_edge and edge_consec_fail < 2
            engine_label = f"Edge ({voice_label})" if try_edge else "Hindi audio"
            _set_job(
                job_id,
                status="synthesizing",
                done_chunks=n,
                total_chunks=total,
                message=f"Synthesising {engine_label} ({n}/{total})\u2026",
            )
            data = b""
            if try_edge:
                try:
                    data = _fetch_edge_tts_chunk(chunks[n], voice_id, job_id=job_id)
                    edge_consec_fail = 0
                except JobCancelledError:
                    raise
                except Exception as exc:
                    edge_consec_fail += 1
                    log.warning(
                        "Edge TTS failed on block %d/%d (%s); falling back to Google TTS",
                        n + 1, total, exc,
                    )
                    _set_job(
                        job_id,
                        message=f"Edge failed, Google TTS fallback ({n}/{total})\u2026",
                    )
                    try:
                        data = _fetch_google_tts_block(chunks[n], job_id=job_id)
                    except JobCancelledError:
                        raise
                    except Exception as ge:
                        raise UpstreamError(f"Audio failed on chunk {n + 1}/{total}: {ge}") from ge
            else:
                try:
                    data = (
                        _fetch_google_tts_block(chunks[n], job_id=job_id)
                        if use_edge
                        else _fetch_tts_chunk(chunks[n], job_id=job_id)
                    )
                except JobCancelledError:
                    raise
                except Exception as e:
                    raise UpstreamError(f"Audio failed on chunk {n + 1}/{total}: {e}") from e

            f.write(data)
            f.flush()
            _set_job(
                job_id,
                done_chunks=n + 1,
                tmp_bytes=f.tell(),
                message=f"Synthesising {engine_label} ({n + 1}/{total})\u2026",
            )
            _sleep_ctl(REQUEST_DELAY_TTS, job_id)


# ── Background job runner ────────────────────────────────────────────────────

def _run_job(job_id: str) -> None:
    try:
        _check_job_control(job_id)
        with JOBS_LOCK:
            job = JOBS.get(job_id)
            if not job:
                raise JobCancelledError()
            mode = job["mode"]
            output_type = job.get("output_type", "audio")
            tts_engine = job.get("tts_engine", "edge_first")
            tts_voice = job.get("tts_voice", DEFAULT_EDGE_VOICE)
            tmp_path = _audio_path(job, tmp=True) if output_type != "text_only" else ""
            final_path = _audio_path(job) if output_type != "text_only" else ""

        hindi_text = _read_text(job_id, "hi")
        if hindi_text is None:
            input_text = _read_text(job_id, "in")
            if not input_text:
                raise ValueError("The original text is no longer on the server. Please upload it again.")
            if mode == "hi_direct":
                needs_translation = False
            elif mode in ("en_to_hi", "translate_to_hi"):
                needs_translation = True
            else:
                needs_translation = not is_mostly_hindi(input_text)
            hindi_text = translate_text(input_text, job_id) if needs_translation else input_text
            _write_text(job_id, "hi", hindi_text)

        text_path = _text_path(job_id, "hi")
        text_size_kb = round(os.path.getsize(text_path) / 1024, 1) if os.path.isfile(text_path) else 0.0
        text_chars = len(hindi_text)

        if output_type == "text_only":
            if not text_chars:
                raise ValueError("Nothing to save: translated text is empty.")
            with JOBS_LOCK:
                job = JOBS.get(job_id)
                ctrl = JOB_CONTROLS.get(job_id)
                if not job or not ctrl or ctrl["cancel"].is_set():
                    raise JobCancelledError()
                job.update(
                    status="done",
                    message="Hindi text ready",
                    chunk_count=0,
                    file_size_mb=0.0,
                    text_chars=text_chars,
                    text_size_kb=text_size_kb,
                    updated_at=time.time(),
                )
            _remove_quiet(_text_path(job_id, "in"))
            _save_state()
            return

        use_edge = (tts_engine == "edge_first") and HAS_EDGE_TTS
        max_chunk = MAX_EDGE_TTS_CHARS if use_edge else MAX_TTS_CHARS
        chunks = [c for c in split_for_tts(hindi_text, max_chars=max_chunk) if _speakable(c)]
        if not chunks:
            raise ValueError("Nothing to speak: the text has no letters or digits.")

        with JOBS_LOCK:
            job = JOBS.get(job_id)
            if not job:
                raise JobCancelledError()
            start = int(job.get("done_chunks") or 0)
            start_bytes = int(job.get("tmp_bytes") or 0)
            valid = (
                0 < start < len(chunks)
                and start_bytes > 0
                and os.path.isfile(tmp_path)
                and os.path.getsize(tmp_path) >= start_bytes
            )
            if not valid:
                start, start_bytes = 0, 0
            job.update(done_chunks=start, tmp_bytes=start_bytes, total_chunks=len(chunks))

        synthesize_chunks(chunks, tmp_path, job_id, start, start_bytes, use_edge=use_edge, voice_key=tts_voice)

        with JOBS_LOCK:
            job = JOBS.get(job_id)
            ctrl = JOB_CONTROLS.get(job_id)
            if not job or not ctrl or ctrl["cancel"].is_set():
                raise JobCancelledError()
            os.replace(tmp_path, final_path)
            job.update(
                status="done",
                message="Complete",
                chunk_count=len(chunks),
                file_size_mb=round(os.path.getsize(final_path) / (1024 * 1024), 2),
                text_chars=text_chars,
                text_size_kb=text_size_kb,
                updated_at=time.time(),
            )
        _remove_quiet(_text_path(job_id, "in"))
        _save_state()
    except JobCancelledError:
        log.info("Job %s cancelled/deleted.", job_id)
        _remove_job_files(job_id)
    except Exception as e:
        log.error("Job %s failed:\n%s", job_id, traceback.format_exc())
        _set_job(job_id, status="error", message=str(e) or type(e).__name__)
        _save_state()


def _new_controls(job_id: str) -> None:
    pause_ev = threading.Event()
    pause_ev.set()
    JOB_CONTROLS[job_id] = {"pause": pause_ev, "cancel": threading.Event()}


def _active_count() -> int:
    return sum(1 for j in JOBS.values() if j.get("status") in ACTIVE_STATUSES)


def _enqueue_job(
    input_text: str,
    mode: str,
    custom_name: str,
    tts_engine: str = "edge_first",
    tts_voice: str = DEFAULT_EDGE_VOICE,
    output_type: str = "audio",
) -> dict:
    job_id = uuid.uuid4().hex[:16]
    _write_text(job_id, "in", input_text)
    now = time.time()
    with JOBS_LOCK:
        if _active_count() >= MAX_ACTIVE_JOBS:
            _remove_job_files(job_id)
            raise QueueFullError(f"Too many active jobs ({MAX_ACTIVE_JOBS}). Wait for some to finish or clear them.")
        filename, text_filename, title = _build_download_name(custom_name, job_id, output_type=output_type)
        _new_controls(job_id)
        JOBS[job_id] = {
            "job_id": job_id,
            "title": title,
            "filename": filename,
            "text_filename": text_filename,
            "file": "" if output_type == "text_only" else f"{job_id}.mp3",
            "mode": mode,
            "output_type": output_type,
            "tts_engine": tts_engine,
            "tts_voice": tts_voice,
            "status": "queued",
            "message": "Queued\u2026",
            "done_parts": 0,
            "total_parts": 0,
            "done_chunks": 0,
            "total_chunks": 0,
            "tmp_bytes": 0,
            "created_at": now,
            "updated_at": now,
        }
    _save_state()
    JOB_EXECUTOR.submit(_run_job, job_id)
    return {"job_id": job_id, "title": title, "filename": filename, "text_filename": text_filename, "output_type": output_type}


def _public(job: dict) -> dict:
    out = {k: v for k, v in job.items() if k not in ("file", "tmp_bytes", "paused_from")}
    out["output_type"] = job.get("output_type", "audio")
    has_text = os.path.isfile(_text_path(job["job_id"], "hi"))
    out["has_text"] = has_text
    if has_text:
        out["text_url"] = f"/text/{job['job_id']}"
        out["text_download_url"] = f"/download-text/{job['job_id']}"
    if job.get("status") == "done":
        has_audio = out["output_type"] != "text_only" and bool(job.get("file")) and os.path.isfile(_audio_path(job))
        out["has_audio"] = has_audio
        if has_audio:
            out["audio_url"] = f"/audio/{job['job_id']}"
            out["download_url"] = f"/download/{job['job_id']}"
    if job.get("status") == "error":
        out["can_retry"] = has_text or os.path.isfile(_text_path(job["job_id"], "in"))
    return out


# ── Guards & headers ─────────────────────────────────────────────────────────

def _proxy_admin_token() -> str:
    return os.environ.get("PROXY_ADMIN_TOKEN", "")


_GUARDED_PREFIXES = ("/api/proxy", "/api/diag")


@app.before_request
def _before():
    if request.path in ("/ping", "/health"):
        return None
    _ensure_started()

    if request.path.startswith(_GUARDED_PREFIXES):
        token = _proxy_admin_token()
        if token:
            supplied = request.headers.get("X-Admin-Token") or ""
            if not hmac.compare_digest(supplied.encode("utf-8"), token.encode("utf-8")):
                return jsonify({"status": "error", "message": "Admin token required."}), 401
    return None


@app.after_request
def _after(resp):
    if resp.mimetype == "application/json" or request.path == "/":
        resp.headers["Cache-Control"] = "no-store"
    return resp


@app.errorhandler(413)
def _too_large(_err):
    return jsonify({"status": "error", "message": "Upload too large (max 10 MB total)."}), 413


# ── Proxy settings & diagnostics API ─────────────────────────────────────────

@app.route("/api/proxy", methods=["GET"])
def api_proxy_get():
    return jsonify({"config": proxy_manager.get_config(), "status": proxy_manager.get_status()})


@app.route("/api/proxy/save", methods=["POST"])
def api_proxy_save():
    data = request.get_json(force=True, silent=True) or {}
    try:
        proxy_manager.update_config(data, bg_refresh=False)
        proxy_manager.resolve_missing_accounts()
        proxy_manager.maybe_refresh_quotas_bg(interval_sec=0)
    except Exception as e:
        return jsonify({"status": "error", "message": str(e)}), 500
    return jsonify({
        "status": "ok",
        "config": proxy_manager.get_config(),
        "proxy_status": proxy_manager.get_status(),
    })


@app.route("/api/proxy/toggle", methods=["POST"])
def api_proxy_toggle():
    data = request.get_json(force=True, silent=True) or {}
    proxy_manager.update_config({"enabled": bool(data.get("enabled", not proxy_manager.enabled))})
    return jsonify({"status": "ok", "proxy_status": proxy_manager.get_status()})


@app.route("/api/proxy/test", methods=["POST"])
def api_proxy_test():
    """
    Test proxies. Body may specify:
      - {"proxy": "http://..."}     -> test one specific proxy
      - {"source": "webshare"}      -> test configured Webshare/env proxies only
      - {"source": "free_proxy"}    -> test scraped Free-Proxy pool (scraping on demand if empty)
      - {} or {"source": "all"}     -> test active/configured + cached free proxies
    """
    data = request.get_json(force=True, silent=True) or {}
    target = (data.get("proxy") or "").strip()
    if target:
        return jsonify({"status": "ok", "results": [proxy_manager.test_proxy(target)]})

    source = (data.get("source") or "all").strip().lower()
    if source == "webshare":
        pool = proxy_manager.configured_proxies()[:25]
        if not pool:
            return jsonify({"status": "error", "message": "No Webshare proxies configured. Add one first."}), 400
    elif source == "free_proxy":
        if not HAS_FREE_PROXY and not proxy_manager._free_proxy_pool:
            return jsonify({"status": "error", "message": "free-proxy package is not installed."}), 400
        if not proxy_manager._free_proxy_pool:
            for _ in range(3):
                proxy_manager.scrape_free_proxy()
        pool = list(proxy_manager._free_proxy_pool)[:5]
        if not pool:
            err = proxy_manager.last_scrape_error or "Could not scrape any working free proxies right now."
            return jsonify({"status": "error", "message": err}), 400
    else:
        pool = proxy_manager.active_pool()[:10] if proxy_manager.is_active() else proxy_manager.configured_proxies()[:10]
        if not pool:
            pool = proxy_manager.configured_proxies()[:10]
        if not pool:
            return jsonify({"status": "error", "message": "No proxies to test. Add some first."}), 400

    with ThreadPoolExecutor(max_workers=min(6, max(1, len(pool)))) as ex:
        results = list(ex.map(proxy_manager.test_proxy, pool))

    return jsonify({
        "status": "ok",
        "source": source,
        "results": results,
        "proxy_status": proxy_manager.get_status(),
    })


@app.route("/api/proxy/scrape", methods=["POST"])
def api_proxy_scrape():
    data = request.get_json(force=True, silent=True) or {}
    use_fp = bool(data.get("free_proxy", proxy_manager.use_free_proxy))
    out = {"free_proxy": None, "proxies": []}
    if use_fp:
        if not HAS_FREE_PROXY:
            out["free_proxy"] = "not installed (pip install free-proxy)"
        else:
            found = []
            for _ in range(3):
                p = proxy_manager.scrape_free_proxy()
                if p and p not in found:
                    found.append(p)
            out["free_proxy"] = len(found)
            out["proxies"] = list(proxy_manager._free_proxy_pool)
    return jsonify({
        "status": "ok",
        "scraped": out,
        "error": proxy_manager.last_scrape_error,
        "proxy_status": proxy_manager.get_status(),
    })


@app.route("/api/proxy/quota", methods=["POST"])
def api_proxy_quota():
    """Save optional account changes first (if posted) and refresh Webshare bandwidth quotas."""
    data = request.get_json(force=True, silent=True) or {}
    if isinstance(data, dict) and "webshare_accounts" in data:
        proxy_manager.update_config(data)
    quotas = proxy_manager.refresh_all_quotas()
    return jsonify({
        "status": "ok",
        "checked": len(quotas),
        "config": proxy_manager.get_config(),
        "proxy_status": proxy_manager.get_status(),
    })


@app.route("/api/diag")
def api_diag():
    """Thread dump for debugging hangs (same protection as proxy API)."""
    frames = sys._current_frames()
    lines = []
    for t in threading.enumerate():
        lines.append(f"--- {t.name} (daemon={t.daemon})")
        fr = frames.get(t.ident)
        if fr:
            lines.extend(x.rstrip() for x in traceback.format_stack(fr)[-6:])
    return app.response_class("\n".join(lines), mimetype="text/plain")


# ── Pages & job creation ─────────────────────────────────────────────────────

@app.route("/")
def index():
    return render_template("index.html")


def _read_mode(value) -> str:
    value = (value or "auto").strip()
    return value if value in VALID_MODES else "auto"


def _read_tts_options(data) -> tuple[str, str]:
    raw_eng = str(data.get("tts_engine") or "").strip().lower()
    raw_use = data.get("use_edge")
    if raw_eng in ("google", "off", "false", "0"):
        engine = "google"
    elif isinstance(raw_use, bool):
        engine = "edge_first" if raw_use else "google"
    elif str(raw_use or "").strip().lower() in ("false", "0", "off", "no"):
        engine = "google"
    else:
        engine = "edge_first"

    raw_voice = str(data.get("tts_voice") or "").strip().lower()
    if raw_voice in EDGE_VOICES:
        voice = raw_voice
    elif "swara" in raw_voice:
        voice = "swara"
    elif "madhur" in raw_voice:
        voice = "madhur"
    else:
        voice = DEFAULT_EDGE_VOICE
    return engine, voice


def _read_output_type(data) -> str:
    raw = str(data.get("output_type") or "").strip().lower()
    return "text_only" if raw in ("text_only", "text", "txt") else "audio"


@app.route("/process", methods=["POST"])
def process():
    data = (request.get_json(force=True, silent=True) or {}) if request.is_json else request.form.to_dict()
    input_text = (data.get("text") or "").replace("\r\n", "\n").strip()
    mode = _read_mode(data.get("mode"))
    output_type = _read_output_type(data)
    tts_engine, tts_voice = _read_tts_options(data)
    custom_name = (data.get("filename") or "").strip()

    if not input_text:
        return jsonify({"status": "error", "message": "Text cannot be empty."}), 400
    if len(input_text) > MAX_INPUT_CHARS:
        return jsonify({
            "status": "error",
            "message": f"Text too long ({len(input_text):,} chars). Maximum is {MAX_INPUT_CHARS:,} chars per run.",
        }), 400
    try:
        info = _enqueue_job(
            input_text, mode, custom_name,
            tts_engine=tts_engine, tts_voice=tts_voice, output_type=output_type,
        )
    except QueueFullError as e:
        return jsonify({"status": "error", "message": str(e)}), 429
    return jsonify({"status": "processing", **info}), 202


@app.route("/process-files", methods=["POST"])
def process_files():
    """Upload one or more .txt files; each becomes its own background job named after the file."""
    files = request.files.getlist("files") or request.files.getlist("file")
    files = [f for f in files if f and (f.filename or "").strip()]
    if not files:
        return jsonify({"status": "error", "message": "Please select at least one .txt file."}), 400
    if len(files) > MAX_FILES_PER_UPLOAD:
        return jsonify({
            "status": "error",
            "message": f"Too many files ({len(files)}). Maximum is {MAX_FILES_PER_UPLOAD} per upload.",
        }), 400

    mode = _read_mode(request.form.get("mode"))
    output_type = _read_output_type(request.form)
    tts_engine, tts_voice = _read_tts_options(request.form)
    override_name = (request.form.get("filename") or "").strip()

    queued, errors = [], []
    for idx, f in enumerate(files):
        base_name = re.split(r"[/\\]", (f.filename or f"file_{idx + 1}.txt").strip())[-1]
        if not base_name.lower().endswith(".txt"):
            errors.append(f"{base_name}: only .txt files are supported.")
            continue
        try:
            text = _decode_txt_bytes(f.read()).strip()
        except ValueError as e:
            errors.append(f"{base_name}: {e}")
            continue
        if not text:
            errors.append(f"{base_name}: file is empty.")
            continue
        if len(text) > MAX_INPUT_CHARS:
            errors.append(f"{base_name}: too long ({len(text):,} chars, max {MAX_INPUT_CHARS:,}).")
            continue

        name = override_name if (len(files) == 1 and override_name) else base_name
        try:
            queued.append(_enqueue_job(
                text, mode, name,
                tts_engine=tts_engine, tts_voice=tts_voice, output_type=output_type,
            ))
        except QueueFullError as e:
            errors.append(f"{base_name}: {e}")
            break

    if not queued:
        return jsonify({"status": "error", "message": " | ".join(errors) or "No valid .txt files."}), 400
    return jsonify({"status": "processing", "jobs": queued, "job_id": queued[0]["job_id"], "errors": errors}), 202


# ── Global Job / File APIs (single source of truth) ──────────────────────────

@app.route("/status/<job_id>")
def job_status(job_id):
    with JOBS_LOCK:
        job = dict(JOBS[job_id]) if job_id in JOBS else None
    if not job:
        return jsonify({"status": "error", "message": "Job not found, deleted or expired."}), 404
    if job["status"] == "done" and not _job_artifact_exists(job):
        _drop_job(job_id)
        return jsonify({"status": "error", "message": "The generated file is no longer available."}), 404
    payload = _public(job)
    if job["status"] in ("done", "error") and os.path.isfile(_text_path(job_id, "hi")):
        payload["hindi_text"] = _read_text(job_id, "hi") or ""
    return jsonify(payload), 200


@app.route("/jobs")
def list_jobs():
    """All jobs (newest first). `stored` = finished jobs whose artifact exists."""
    with JOBS_LOCK:
        all_jobs = [dict(j) for j in JOBS.values()]
    items, gone = [], []
    for j in all_jobs:
        if j["status"] == "done" and not _job_artifact_exists(j):
            gone.append(j["job_id"])
            continue
        items.append(_public(j))
    for jid in gone:
        _drop_job(jid)
    items.sort(key=lambda j: j.get("created_at", 0), reverse=True)
    running = sum(1 for j in items if j["status"] in ACTIVE_STATUSES)
    stored = sum(1 for j in items if j["status"] == "done")
    return jsonify({"status": "ok", "jobs": items, "count": len(items), "running": running, "stored": stored})


@app.route("/files")
def list_files():
    """Finished audio and Hindi text outputs - derived directly from jobs so Stored & Jobs match."""
    entries = []
    with JOBS_LOCK:
        done_jobs = [dict(j) for j in JOBS.values() if j.get("status") == "done"]
    for j in done_jobs:
        jid = j["job_id"]
        is_text_only = j.get("output_type") == "text_only"
        main_path = _text_path(jid, "hi") if is_text_only else _audio_path(j)
        try:
            st = os.stat(main_path)
        except OSError:
            continue
        has_text = os.path.isfile(_text_path(jid, "hi"))
        text_kb = round(os.path.getsize(_text_path(jid, "hi")) / 1024, 1) if has_text else 0.0
        entry = {
            "job_id": jid,
            "output_type": "text_only" if is_text_only else "audio",
            "filename": j["filename"],
            "text_filename": j.get("text_filename") or f"{jid}_hi.txt",
            "title": j.get("title"),
            "size_kb": round(st.st_size / 1024, 1 if is_text_only else 0),
            "text_size_kb": text_kb,
            "mtime": int(st.st_mtime),
            "has_audio": not is_text_only,
            "has_text": has_text,
        }
        if not is_text_only:
            entry["audio_url"] = f"/audio/{jid}"
            entry["download_url"] = f"/download/{jid}"
        if has_text:
            entry["text_url"] = f"/text/{jid}"
            entry["text_download_url"] = f"/download-text/{jid}"
        entries.append(entry)
    entries.sort(key=lambda x: x["mtime"], reverse=True)
    return jsonify({"status": "ok", "files": entries, "count": len(entries)})


@app.route("/jobs/<job_id>/pause", methods=["POST"])
def pause_job(job_id):
    with JOBS_LOCK:
        job, ctrl = JOBS.get(job_id), JOB_CONTROLS.get(job_id)
        if not job or not ctrl:
            return jsonify({"status": "error", "message": "Job not found."}), 404
        if job["status"] not in RUNNING_STATUSES:
            return jsonify({"status": "error", "message": f"Cannot pause a job that is '{job['status']}'."}), 400
        job["paused_from"] = job["status"]
        job["status"] = "paused"
        job["message"] = "Paused \u2014 " + str(job.get("message", "")).replace("Paused \u2014 ", "")
        job["updated_at"] = time.time()
        ctrl["pause"].clear()
    _DIRTY.set()
    return jsonify({"status": "ok", "job_status": "paused"})


@app.route("/jobs/<job_id>/resume", methods=["POST"])
def resume_job(job_id):
    with JOBS_LOCK:
        job, ctrl = JOBS.get(job_id), JOB_CONTROLS.get(job_id)
        if not job or not ctrl:
            return jsonify({"status": "error", "message": "Job not found."}), 404
        if job["status"] != "paused":
            return jsonify({"status": "error", "message": "Job is not paused."}), 400
        job["status"] = job.get("paused_from") or "synthesizing"
        job["message"] = "Resuming\u2026"
        job["updated_at"] = time.time()
        ctrl["pause"].set()
        new_status = job["status"]
    _DIRTY.set()
    return jsonify({"status": "ok", "job_status": new_status})


@app.route("/jobs/<job_id>/retry", methods=["POST"])
def retry_job(job_id):
    """Re-run a failed/interrupted job, resuming from the last finished audio chunk when possible."""
    with JOBS_LOCK:
        job = JOBS.get(job_id)
        if not job:
            return jsonify({"status": "error", "message": "Job not found."}), 404
        if job["status"] != "error":
            return jsonify({"status": "error", "message": "Only failed jobs can be retried."}), 400
        if not (os.path.isfile(_text_path(job_id, "hi")) or os.path.isfile(_text_path(job_id, "in"))):
            return jsonify({"status": "error", "message": "Original text is gone; please upload it again."}), 400
        if _active_count() >= MAX_ACTIVE_JOBS:
            return jsonify({"status": "error", "message": "Too many active jobs."}), 429
        if not os.path.isfile(_text_path(job_id, "hi")):
            job.update(done_chunks=0, tmp_bytes=0)
        _new_controls(job_id)
        job.update(status="queued", message="Queued (retry)\u2026", updated_at=time.time())
    _save_state()
    JOB_EXECUTOR.submit(_run_job, job_id)
    return jsonify({"status": "ok", "job_status": "queued"})


@app.route("/jobs/<job_id>/delete", methods=["POST"])
def delete_job(job_id):
    """Stop (if running/paused) and remove a job together with all of its files."""
    with JOBS_LOCK:
        if job_id not in JOBS:
            return jsonify({"status": "error", "message": "Job not found."}), 404
    _drop_job(job_id)
    return jsonify({"status": "deleted", "job_id": job_id})


def _send_audio(job_id: str, attachment: bool):
    with JOBS_LOCK:
        job = dict(JOBS[job_id]) if job_id in JOBS else None
    if not job or job["status"] != "done" or not job.get("file"):
        return jsonify({"status": "error", "message": "File not found."}), 404
    if not os.path.isfile(_audio_path(job)):
        _drop_job(job_id)
        return jsonify({"status": "error", "message": "File no longer available."}), 404
    return send_from_directory(
        AUDIO_DIR, job["file"], mimetype="audio/mpeg", as_attachment=attachment,
        download_name=job["filename"], conditional=True, max_age=0,
    )


@app.route("/audio/<job_id>")
def stream_audio(job_id):
    return _send_audio(job_id, attachment=False)


@app.route("/download/<job_id>")
def download_audio(job_id):
    return _send_audio(job_id, attachment=True)


def _send_text(job_id: str, attachment: bool):
    with JOBS_LOCK:
        job = dict(JOBS[job_id]) if job_id in JOBS else None
    if not job:
        return jsonify({"status": "error", "message": "Text file not found."}), 404
    if not os.path.isfile(_text_path(job_id, "hi")):
        return jsonify({"status": "error", "message": "Hindi text is not available yet."}), 404
    dl_name = job.get("text_filename") or f"hindi_{job_id}.txt"
    return send_from_directory(
        TEXT_DIR, f"{job_id}.hi.txt", mimetype="text/plain; charset=utf-8",
        as_attachment=attachment, download_name=dl_name, max_age=0,
    )


@app.route("/text/<job_id>")
def view_text(job_id):
    return _send_text(job_id, attachment=False)


@app.route("/download-text/<job_id>")
def download_text(job_id):
    return _send_text(job_id, attachment=True)


@app.route("/delete-all", methods=["POST"])
def delete_all():
    """
    Delete all jobs and stored audio/text files. If any job is still running or paused and
    `force` is not true, returns 409 so the UI can ask whether to stop them.
    """
    data = request.get_json(force=True, silent=True) or {}
    force = bool(data.get("force", False))
    with JOBS_LOCK:
        all_ids = list(JOBS.keys())
        active = [jid for jid in all_ids if JOBS[jid].get("status") in ACTIVE_STATUSES]
        if active and not force:
            return jsonify({
                "status": "confirm_needed",
                "active_count": len(active),
                "message": f"{len(active)} job(s) are still running or paused.",
            }), 409
        snapshot = {jid: dict(JOBS[jid]) for jid in all_ids}
        for jid in all_ids:
            JOBS.pop(jid, None)
            ctrl = JOB_CONTROLS.pop(jid, None)
            if ctrl:
                ctrl["cancel"].set()
                ctrl["pause"].set()
    deleted_files = 0
    for jid in all_ids:
        j = snapshot[jid]
        if (j.get("file") and os.path.isfile(os.path.join(AUDIO_DIR, f"{jid}.mp3"))) or (
            j.get("output_type") == "text_only" and os.path.isfile(_text_path(jid, "hi"))
        ):
            deleted_files += 1
        _remove_job_files(jid)
    _save_state()
    return jsonify({"status": "ok", "deleted": deleted_files, "cleared_jobs": len(all_ids)})


@app.route("/ping", methods=["GET", "HEAD"])
def ping():
    return jsonify({"status": "ok", "message": "pong", "timestamp": int(time.time())})


@app.route("/health", methods=["GET", "HEAD"])
def health():
    return jsonify({
        "status": "healthy",
        "timestamp": int(time.time()),
        "auth_required": bool(_proxy_admin_token()),
        "has_edge_tts": HAS_EDGE_TTS,
        "proxy": proxy_manager.get_status(),
    })


if __name__ == "__main__":
    debug = os.environ.get("FLASK_DEBUG") == "1"
    app.run(
        host="127.0.0.1" if debug else "0.0.0.0",
        port=_env_int("PORT", 5000),
        debug=debug,
        use_reloader=False,
        threaded=True,
    )
