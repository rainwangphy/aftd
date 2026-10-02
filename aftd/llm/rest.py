"""The plumbing the stdlib-HTTP backends (Gemini, DeepSeek) share.

Each of them speaks its own wire format but hands the agent loop the same thing:
a list of `Block`s that look like Anthropic content blocks, wrapped in a `Reply`.
Only stdlib HTTP is used, so `anthropic` stays the sole third-party dependency
and an Anthropic-less machine can still run the system end to end.
"""

from __future__ import annotations

import json
import os
import time
import types
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable

from ..config import Config
from .base import Reply, backoff

RETRY_STATUS = {408, 429, 500, 502, 503, 504}


@dataclass
class Block:
    """One piece of a provider's reply, viewed through the Anthropic block interface."""

    type: str  # text | thinking | tool_use | other
    raw: dict  # the fragment exactly as the provider sent it
    text: str = ""
    id: str = ""
    name: str = ""
    input: dict = field(default_factory=dict)


def system_text(system: str | list[dict]) -> str:
    if isinstance(system, str):
        return system
    return "\n\n".join(b.get("text", "") for b in system if isinstance(b, dict))


def lookup_price(
    prices: dict[str, tuple[float, float]], model: str, default: tuple[float, float]
) -> tuple[float, float]:
    """Longest-prefix match, so dated/suffixed variants resolve to their family."""
    best = ""
    for k in prices:
        if model.startswith(k) and len(k) > len(best):
            best = k
    return prices[best] if best else default


def load_api_key(
    cfg: Config | None, *, label: str, env_vars: tuple[str, ...], key_file_attr: str
) -> str:
    """The key from the first non-empty env var, else from the configured key file."""
    for var in env_vars:
        if os.environ.get(var, "").strip():
            return os.environ[var].strip()
    rel = getattr(cfg, key_file_attr, None) or getattr(Config, key_file_attr)
    p = Path(rel).expanduser()
    if not p.is_absolute():
        p = (getattr(cfg, "root", Path.cwd()) if cfg else Path.cwd()) / p
    if p.exists():
        key = p.read_text().strip()
        if key:
            return key
    raise RuntimeError(f"No {label} API key. Set {env_vars[0]} or put the key in {p}.")


def post_json(url: str, body: dict, headers: dict[str, str], timeout: float) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps(body).encode("utf-8"),
        headers={**headers, "Content-Type": "application/json"},
    )
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return json.loads(r.read().decode("utf-8"))


def with_retries(
    post: Callable[[], dict],
    *,
    label: str,
    max_retries: int,
    log: Callable[[str], None],
) -> dict:
    """Run `post`, retrying transient HTTP and network failures with backoff."""
    last: Exception | None = None
    for attempt in range(max_retries):
        try:
            return post()
        except urllib.error.HTTPError as e:
            detail = e.read().decode("utf-8", "replace")[:1500]
            if e.code not in RETRY_STATUS:
                raise RuntimeError(f"{label} {e.code}: {detail}") from e
            last = e
            log(f"llm: {label.lower()} {e.code}; retrying")
        except (
            urllib.error.URLError,
            TimeoutError,
            OSError,
            json.JSONDecodeError,
        ) as e:
            last = e
            log(f"llm: {type(e).__name__}; retrying")
        time.sleep(backoff(attempt))
    raise RuntimeError(f"{label} call failed after {max_retries} attempts") from last


def make_reply(blocks: list[Block], stop: str, usage: Any) -> Reply:
    msg = types.SimpleNamespace(content=blocks, stop_reason=stop, usage=usage)
    text = "".join(b.text for b in blocks if b.type == "text")
    tool_uses = [b for b in blocks if b.type == "tool_use"]
    return Reply(
        message=msg, text=text, tool_uses=tool_uses, stop_reason=stop, usage=usage
    )
