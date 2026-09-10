"""DeepSeek backend, drop-in for `llm.LLM`.

Speaks DeepSeek's OpenAI-compatible Chat Completions API but presents the same
surface as the Anthropic wrapper: `call(...) -> Reply`, where
`Reply.message.content` is a list of blocks carrying `.type` / `.text` / `.name`
/ `.input` / `.id`. The agent loop in `agents/base.py` therefore needs no
provider knowledge.

Two shape mismatches do the real work here.

*Tool results.* Anthropic carries them as `tool_result` blocks inside one user
message; DeepSeek wants one `role: "tool"` message per call. DeepSeek also
*rejects* (400) any assistant turn whose `tool_calls` are not each answered, so
the split has to be exhaustive and has to stay ordered -- all tool messages
first, and only then the trailing budget note the agent loop appends as a text
block alongside the results.

*Reasoning.* `reasoning_content` comes back on the assistant message and is kept
on the block for logging, but is deliberately *not* replayed: the
OpenAI-compatible convention is that reasoning is not fed back, and DeepSeek
needs no signature round-trip the way Gemini 3 does.

Only stdlib HTTP is used, so `pip install anthropic` stays the sole dependency.
"""

from __future__ import annotations

import json
import os
import random
import time
import types
import urllib.error
import urllib.request
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Sequence

from .config import Config, ModelSpec
from .llm import Reply

API_ROOT = "https://api.deepseek.com"

# USD per million tokens (cache-miss input, output). BEST-EFFORT ESTIMATES for
# the run-cost readout only -- they are not load-bearing, and no published price
# sheet was consulted when this was written. Correct them before quoting a cost.
PRICES = {
    "deepseek-flash": (0.28, 0.42),
    "deepseek-v4-pro": (0.28, 1.10),
}
CACHE_HIT_DISCOUNT = 0.1  # DeepSeek bills a cache hit at a fraction of the miss


def price(model: str) -> tuple[float, float]:
    """Longest-prefix match, so dated/suffixed variants resolve to their family."""
    best = ""
    for k in PRICES:
        if model.startswith(k) and len(k) > len(best):
            best = k
    return PRICES[best] if best else (0.28, 1.10)


def estimate_cost(
    model: str,
    input_tokens: int,
    output_tokens: int,
    cache_read: int = 0,
    cache_write: int = 0,
) -> float:
    inp, out = price(model)
    # DeepSeek populates its context cache server-side; there is no write charge.
    return (
        input_tokens * inp
        + cache_read * inp * CACHE_HIT_DISCOUNT
        + output_tokens * out
    ) / 1_000_000


# The curriculum's five efforts onto the three OpenAI-compatible values.
# NOTE: DeepSeek silently ignores unknown request fields, and a low/high A-B on a
# hard prompt came back inconclusive (n=3, overlapping spreads), so treat this as
# best-effort: if the knob is a no-op the model simply runs at its default.
REASONING_EFFORT = {
    "low": "low",
    "medium": "medium",
    "high": "high",
    "xhigh": "high",
    "max": "high",
}
# Reasoning is on unless it is switched off *explicitly*: omitting the field
# leaves it enabled, so `ModelSpec(thinking=False)` has to say "none" or it is a
# promise the request never keeps. Switching it off is also the only way to pin
# the model to a tool call -- thinking mode rejects a forced `tool_choice` -- so
# a caller that must have structured output has somewhere to go.
NO_REASONING = "none"

RETRY_STATUS = {408, 429, 500, 502, 503, 504}

# Reasoning shares `max_tokens` with the answer, so a budget sized for a short
# structured reply can be spent entirely on thinking -- the reply then arrives
# truncated (finish_reason="length") or empty. The 8k the curriculum gives the
# verifier did exactly that to a judge call: ~3.9k of reasoning, no arguments
# left. Thinking mode also *rejects* a forced `tool_choice` ("Thinking mode does
# not support this tool_choice"), so there is no way to insist on the tool call
# instead. Headroom is the only lever, hence a floor rather than a cap.
#
# Sized from what reasoning actually costs on this workload rather than from the
# answers: a single `formalize` call was measured at 9.9k reasoning tokens, and a
# 16k floor still truncated a `report_lean_verdict` mid-arguments. 32k leaves a
# long Lean statement room to land after thinking that long.
THINKING_FLOOR = 32768


@dataclass
class Block:
    """One piece of a DeepSeek assistant message, as an Anthropic-shaped block."""

    type: str  # text | thinking | tool_use
    raw: dict  # the fragment as DeepSeek sent it
    text: str = ""
    id: str = ""
    name: str = ""
    input: dict = field(default_factory=dict)


# --------------------------------------------------------------- conversion
def _system_text(system: str | list[dict]) -> str:
    if isinstance(system, str):
        return system
    return "\n\n".join(b.get("text", "") for b in system if isinstance(b, dict))


def _as_text(body: Any) -> str:
    return body if isinstance(body, str) else json.dumps(body, default=str)


def _tool_calls_of(blocks: Sequence[Any]) -> list[dict]:
    """Rebuild the wire-form `tool_calls` array from assistant blocks."""
    out = []
    for b in blocks:
        kind = b.get("type") if isinstance(b, dict) else getattr(b, "type", "")
        if kind != "tool_use":
            continue
        if isinstance(b, dict):
            tid, name, args = b.get("id", ""), b.get("name", ""), b.get("input") or {}
        else:
            tid = getattr(b, "id", "")
            name = getattr(b, "name", "")
            args = getattr(b, "input", {}) or {}
        out.append(
            {
                "id": tid,
                "type": "function",
                "function": {"name": name, "arguments": json.dumps(dict(args))},
            }
        )
    return out


def _assistant_message(content: Any) -> dict:
    if isinstance(content, str):
        return {"role": "assistant", "content": content}
    texts = []
    for b in content or []:
        kind = b.get("type") if isinstance(b, dict) else getattr(b, "type", "")
        if kind != "text":  # thinking is not replayed; tool_use is handled below
            continue
        texts.append(b.get("text", "") if isinstance(b, dict) else getattr(b, "text", ""))
    msg: dict[str, Any] = {"role": "assistant", "content": "".join(texts)}
    calls = _tool_calls_of(content or [])
    if calls:
        msg["tool_calls"] = calls
    return msg


def _user_messages(content: Any) -> list[dict]:
    """One Anthropic user turn -> the DeepSeek messages it becomes.

    Tool results must each become their own `role: "tool"` message and must all
    precede any plain text from the same turn, or DeepSeek 400s the request.
    """
    if isinstance(content, str):
        return [{"role": "user", "content": content}] if content.strip() else []

    tool_msgs: list[dict] = []
    texts: list[str] = []
    for b in content or []:
        if not isinstance(b, dict):
            kind = getattr(b, "type", "")
            if kind == "text":
                texts.append(getattr(b, "text", ""))
            continue
        if b.get("type") == "tool_result":
            body = _as_text(b.get("content") or "")
            if b.get("is_error"):
                # DeepSeek has no error flag on a tool message; say it in-band.
                body = f"Error: {body}" if body else "Error"
            tool_msgs.append(
                {
                    "role": "tool",
                    "tool_call_id": b.get("tool_use_id", ""),
                    "content": body or "(no output)",
                }
            )
        elif b.get("type") == "text":
            texts.append(b.get("text", ""))

    joined = "".join(texts)
    if joined.strip():
        tool_msgs.append({"role": "user", "content": joined})
    return tool_msgs


def _to_messages(system: str | list[dict], messages: list[dict]) -> list[dict]:
    out: list[dict] = []
    sys_text = _system_text(system)
    if sys_text.strip():
        out.append({"role": "system", "content": sys_text})
    for msg in messages:
        content = msg.get("content")
        if msg.get("role") == "assistant":
            out.append(_assistant_message(content))
        else:
            out.extend(_user_messages(content))
    return out


def _to_tools(tools: Sequence[dict] | None) -> list[dict]:
    if not tools:
        return []
    return [
        {
            "type": "function",
            "function": {
                "name": t["name"],
                "description": t.get("description", ""),
                "parameters": t.get("input_schema")
                or {"type": "object", "properties": {}},
            },
        }
        for t in tools
    ]


def _blocks_of(message: dict) -> tuple[list[Block], list[str]]:
    """Decode an assistant message into blocks, plus the names of any calls whose
    arguments did not parse (truncation, usually)."""
    blocks: list[Block] = []
    malformed: list[str] = []
    reasoning = message.get("reasoning_content") or ""
    if reasoning:
        blocks.append(
            Block("thinking", {"reasoning_content": reasoning}, text=reasoning)
        )
    text = message.get("content") or ""
    if text:
        blocks.append(Block("text", {"content": text}, text=text))
    for i, call in enumerate(message.get("tool_calls") or []):
        fn = call.get("function") or {}
        raw_args = fn.get("arguments") or "{}"
        try:
            args = json.loads(raw_args)
            if not isinstance(args, dict):
                args = {"value": args}
        except json.JSONDecodeError:
            # Arguments cut off mid-JSON. Presenting this as a real call with
            # empty input is worse than dropping it: a caller that reads the
            # arguments as the answer (the round-trip judge does) sees a
            # confident empty verdict rather than a failure it can retry.
            malformed.append(fn.get("name", "?"))
            continue
        blocks.append(
            Block(
                "tool_use",
                call,
                id=call.get("id") or f"call_{i}",
                name=fn.get("name", ""),
                input=args,
            )
        )
    return blocks, malformed


def _usage(raw: dict) -> Any:
    prompt = int(raw.get("prompt_tokens") or 0)
    hit = int(raw.get("prompt_cache_hit_tokens") or 0)
    miss = raw.get("prompt_cache_miss_tokens")
    # `completion_tokens` already includes reasoning_tokens (reasoning counts
    # against max_tokens), so it must not be added a second time.
    return types.SimpleNamespace(
        input_tokens=int(miss) if miss is not None else max(0, prompt - hit),
        output_tokens=int(raw.get("completion_tokens") or 0),
        cache_read_input_tokens=hit,
        cache_creation_input_tokens=0,
    )


# --------------------------------------------------------------------- key
def load_api_key(cfg: Config | None = None) -> str:
    if os.environ.get("DEEPSEEK_API_KEY", "").strip():
        return os.environ["DEEPSEEK_API_KEY"].strip()
    rel = (
        getattr(cfg, "deepseek_key_file", "api_keys/deepseek_api.txt")
        if cfg
        else "api_keys/deepseek_api.txt"
    )
    p = Path(rel).expanduser()
    if not p.is_absolute():
        p = (getattr(cfg, "root", Path.cwd()) if cfg else Path.cwd()) / p
    if p.exists():
        key = p.read_text().strip()
        if key:
            return key
    raise RuntimeError(
        f"No DeepSeek API key. Set DEEPSEEK_API_KEY or put the key in {p}."
    )


# --------------------------------------------------------------------- LLM
class DeepSeekLLM:
    def __init__(
        self,
        *,
        cfg: Config | None = None,
        api_key: str | None = None,
        log: Callable[[str], None] | None = None,
        on_usage: Callable[[str, str, Any], None] | None = None,
        timeout: float = 1800.0,
    ):
        self.api_key = api_key or load_api_key(cfg)
        self.timeout = timeout
        self.log = log or (lambda m: None)
        self.on_usage = on_usage or (lambda agent, model, usage: None)

    # ------------------------------------------------------------- transport
    def _post(self, body: dict) -> dict:
        req = urllib.request.Request(
            f"{API_ROOT}/chat/completions",
            data=json.dumps(body).encode("utf-8"),
            headers={
                "Authorization": f"Bearer {self.api_key}",
                "Content-Type": "application/json",
            },
        )
        with urllib.request.urlopen(req, timeout=self.timeout) as r:
            return json.loads(r.read().decode("utf-8"))

    # ------------------------------------------------------------------ call
    def call(
        self,
        *,
        spec: ModelSpec,
        system: str | list[dict],
        messages: list[dict],
        tools: Sequence[dict] | None = None,
        agent: str = "?",
        max_retries: int = 5,
    ) -> Reply:
        body: dict[str, Any] = {
            "model": spec.model,
            "messages": _to_messages(system, messages),
            "max_tokens": (
                max(spec.max_tokens, THINKING_FLOOR)
                if spec.thinking
                else spec.max_tokens
            ),
        }
        body["reasoning_effort"] = (
            REASONING_EFFORT.get(spec.effort, "high")
            if spec.thinking
            else NO_REASONING
        )
        if tools:
            body["tools"] = _to_tools(tools)
            # With reasoning off the API accepts a forced choice, and every
            # caller here wants a tool call: the agent loop treats a turn
            # without one as a failure to be nudged, and the round-trip judge
            # reads the arguments as its verdict.
            body["tool_choice"] = "auto" if spec.thinking else "required"

        data: dict | None = None
        last: Exception | None = None
        for attempt in range(max_retries):
            try:
                data = self._post(body)
                break
            except urllib.error.HTTPError as e:
                detail = e.read().decode("utf-8", "replace")[:1500]
                if e.code not in RETRY_STATUS:
                    raise RuntimeError(f"DeepSeek {e.code}: {detail}") from e
                last = e
                self.log(f"llm: deepseek {e.code}; retrying")
            except (
                urllib.error.URLError,
                TimeoutError,
                OSError,
                json.JSONDecodeError,
            ) as e:
                last = e
                self.log(f"llm: {type(e).__name__}; retrying")
            time.sleep(min(120, 2**attempt * 5) * (0.5 + random.random()))
        if data is None:
            raise RuntimeError(
                f"DeepSeek call failed after {max_retries} attempts"
            ) from last

        usage = _usage(data.get("usage") or {})
        self.on_usage(agent, spec.model, usage)

        choices = data.get("choices") or []
        choice = choices[0] if choices else {}
        finish = choice.get("finish_reason") or ""
        blocks, malformed = _blocks_of(choice.get("message") or {})
        if malformed:
            note = (
                f"Your call to {', '.join(malformed)} was cut off before its "
                "arguments were complete, so it was discarded. Re-issue it, "
                "more briefly, with valid JSON arguments."
            )
            blocks.append(Block("text", {"content": note}, text=note))
            self.log(f"llm: deepseek truncated call to {', '.join(malformed)}")
        if not blocks:
            note = f"(no content returned; finish_reason={finish or 'unknown'})"
            blocks.append(Block("text", {"content": note}, text=note))

        tool_uses = [b for b in blocks if b.type == "tool_use"]
        if finish == "content_filter":
            stop = "refusal"
            self.log("llm: deepseek blocked (content_filter)")
        elif tool_uses:
            stop = "tool_use"
        elif finish == "length":
            stop = "max_tokens"
        else:
            stop = "end_turn"

        msg = types.SimpleNamespace(content=blocks, stop_reason=stop, usage=usage)
        text = "".join(b.text for b in blocks if b.type == "text")
        return Reply(
            message=msg, text=text, tool_uses=tool_uses, stop_reason=stop, usage=usage
        )
