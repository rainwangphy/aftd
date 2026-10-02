"""Gemini backend.

Speaks the Google Generative Language REST API but presents the same surface as
the Anthropic wrapper: `call(...) -> Reply`, where `Reply.message.content` is a
list of blocks carrying `.type` / `.text` / `.name` / `.input` / `.id`. The agent
loop in `agents/base.py` therefore needs no provider knowledge.

The blocks keep the *raw* Gemini part alongside the decoded view. That matters:
Gemini 3 attaches a `thoughtSignature` to function calls, and multi-turn tool use
only stays coherent if those parts are handed back verbatim -- which is exactly
what the agent loop does when it appends `reply.message.content` to the history.
"""

from __future__ import annotations

import json
import types
from typing import Any, Callable, Sequence

from ..config import Config, ModelSpec
from .base import Reply
from .rest import (
    Block,
    load_api_key as _load_key,
    lookup_price,
    make_reply,
    post_json,
    system_text,
    with_retries,
)

API_ROOT = "https://generativelanguage.googleapis.com/v1beta"

# USD per million tokens (input, output), for the run-cost readout only.
# Published list prices; preview models are best-effort estimates.
PRICES = {
    "gemini-3.1-pro": (2.00, 12.00),
    "gemini-3-pro": (2.00, 12.00),
    "gemini-3.8-flash": (0.30, 2.50),
    "gemini-3.7-flash": (0.30, 2.50),
    "gemini-3.6-flash": (0.30, 2.50),
    "gemini-3.5-flash": (0.30, 2.50),
    "gemini-3.1-flash": (0.30, 2.50),
    "gemini-3-flash": (0.30, 2.50),
    "gemini-2.5-pro": (1.25, 10.00),
    "gemini-2.5-flash": (0.30, 2.50),
    "gemini-pro-latest": (2.00, 12.00),
    "gemini-flash-latest": (0.30, 2.50),
}


def price(model: str) -> tuple[float, float]:
    return lookup_price(PRICES, model, (2.00, 12.00))


def estimate_cost(
    model: str,
    input_tokens: int,
    output_tokens: int,
    cache_read: int = 0,
    cache_write: int = 0,
) -> float:
    inp, out = price(model)
    return (
        input_tokens * inp
        + cache_read * inp * 0.25
        + cache_write * inp
        + output_tokens * out
    ) / 1_000_000


# `thinkingLevel` (Gemini 3) accepts low|medium|high only; the curriculum's
# `xhigh`/`max` efforts saturate at high.
THINK_LEVEL = {
    "low": "low",
    "medium": "medium",
    "high": "high",
    "xhigh": "high",
    "max": "high",
}
# Older families take an explicit token budget instead.
THINK_BUDGET = {"low": 4096, "medium": 8192, "high": 24576, "xhigh": 32768, "max": -1}

# Keys the Gemini function-declaration schema accepts. Anything else (notably
# `additionalProperties` and `$schema`) makes the request a 400.
SCHEMA_KEYS = {
    "type",
    "description",
    "enum",
    "items",
    "properties",
    "required",
    "nullable",
    "format",
    "minimum",
    "maximum",
    "default",
    "anyOf",
    "title",
    "minItems",
    "maxItems",
    "pattern",
    "example",
}

BLOCKED_FINISH = {
    "SAFETY",
    "RECITATION",
    "PROHIBITED_CONTENT",
    "BLOCKLIST",
    "SPII",
    "IMAGE_SAFETY",
}


# --------------------------------------------------------------- conversion
def _sanitize(schema: Any) -> Any:
    if not isinstance(schema, dict):
        return schema
    out: dict[str, Any] = {}
    for k, v in schema.items():
        if k not in SCHEMA_KEYS:
            continue
        if k == "properties" and isinstance(v, dict):
            out[k] = {pk: _sanitize(pv) for pk, pv in v.items()}
        elif k == "items":
            out[k] = _sanitize(v)
        elif k == "anyOf" and isinstance(v, list):
            out[k] = [_sanitize(x) for x in v]
        else:
            out[k] = v
    return out


def _block_view(part: dict, idx: int) -> Block:
    if "functionCall" in part:
        fc = part["functionCall"] or {}
        name = fc.get("name", "")
        return Block(
            "tool_use",
            part,
            id=fc.get("id") or f"fc_{idx}_{name}",
            name=name,
            input=dict(fc.get("args") or {}),
        )
    if "text" in part:
        return Block(
            "thinking" if part.get("thought") else "text",
            part,
            text=part.get("text") or "",
        )
    return Block("other", part)


def _to_contents(messages: list[dict]) -> list[dict]:
    """Anthropic-shaped history -> Gemini `contents`.

    Assistant turns are replayed from the raw parts we stored, which preserves
    the thought signatures Gemini 3 requires across tool-calling turns.
    """
    id_to_name: dict[str, str] = {}
    out: list[dict] = []
    for msg in messages:
        role = "model" if msg.get("role") == "assistant" else "user"
        content = msg.get("content")
        parts: list[dict] = []

        if isinstance(content, str):
            parts = [{"text": content}] if content.strip() else []
        else:
            for b in content or []:
                if isinstance(b, Block):
                    if b.type == "tool_use":
                        id_to_name[b.id] = b.name
                    parts.append(b.raw)
                    continue
                if not isinstance(b, dict):  # scripted-test namespaces
                    kind = getattr(b, "type", "")
                    if kind == "tool_use":
                        id_to_name[getattr(b, "id", "")] = getattr(b, "name", "")
                        parts.append(
                            {
                                "functionCall": {
                                    "name": getattr(b, "name", ""),
                                    "args": dict(getattr(b, "input", {})),
                                }
                            }
                        )
                    elif kind == "text":
                        parts.append({"text": getattr(b, "text", "")})
                    continue
                kind = b.get("type")
                if kind == "tool_result":
                    tid = b.get("tool_use_id", "")
                    body = b.get("content") or ""
                    if not isinstance(body, str):
                        body = json.dumps(body, default=str)
                    payload = {"error": body} if b.get("is_error") else {"output": body}
                    fr: dict[str, Any] = {
                        "name": id_to_name.get(tid, tid),
                        "response": payload,
                    }
                    if tid and not tid.startswith("fc_"):
                        fr["id"] = tid
                    parts.append({"functionResponse": fr})
                elif kind == "text":
                    parts.append({"text": b.get("text", "")})

        if parts:
            out.append({"role": role, "parts": parts})
    return out


def _to_tools(tools: Sequence[dict] | None) -> list[dict]:
    if not tools:
        return []
    decls = [
        {
            "name": t["name"],
            "description": t.get("description", ""),
            "parameters": _sanitize(
                t.get("input_schema") or {"type": "object", "properties": {}}
            ),
        }
        for t in tools
    ]
    return [{"functionDeclarations": decls}]


def _usage(meta: dict) -> Any:
    cached = int(meta.get("cachedContentTokenCount") or 0)
    prompt = int(meta.get("promptTokenCount") or 0)
    return types.SimpleNamespace(
        input_tokens=max(0, prompt - cached),
        output_tokens=int(meta.get("candidatesTokenCount") or 0)
        + int(meta.get("thoughtsTokenCount") or 0),
        cache_read_input_tokens=cached,
        cache_creation_input_tokens=0,
    )


# --------------------------------------------------------------------- key
def load_api_key(cfg: Config | None = None) -> str:
    return _load_key(
        cfg,
        label="Gemini",
        env_vars=("GEMINI_API_KEY", "GOOGLE_API_KEY"),
        key_file_attr="gemini_key_file",
    )


# --------------------------------------------------------------------- LLM
class GeminiLLM:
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
    def _post(self, model: str, body: dict) -> dict:
        return post_json(
            f"{API_ROOT}/models/{model}:generateContent",
            body,
            {"x-goog-api-key": self.api_key},
            self.timeout,
        )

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
        gen: dict[str, Any] = {"maxOutputTokens": spec.max_tokens}
        legacy = spec.model.startswith(("gemini-1", "gemini-2"))
        if legacy:
            gen["thinkingConfig"] = {
                "thinkingBudget": (
                    THINK_BUDGET.get(spec.effort, 24576) if spec.thinking else 0
                ),
                "includeThoughts": bool(spec.thinking),
            }
        else:
            gen["thinkingConfig"] = {
                "thinkingLevel": (
                    THINK_LEVEL.get(spec.effort, "high") if spec.thinking else "low"
                ),
                "includeThoughts": True,
            }

        body: dict[str, Any] = {
            "contents": _to_contents(messages),
            "generationConfig": gen,
        }
        sys_text = system_text(system)
        if sys_text.strip():
            body["systemInstruction"] = {"parts": [{"text": sys_text}]}
        if tools:
            body["tools"] = _to_tools(tools)
            body["toolConfig"] = {"functionCallingConfig": {"mode": "AUTO"}}

        data = with_retries(
            lambda: self._post(spec.model, body),
            label="Gemini",
            max_retries=max_retries,
            log=self.log,
        )
        usage = _usage(data.get("usageMetadata") or {})
        self.on_usage(agent, spec.model, usage)

        blocked = (data.get("promptFeedback") or {}).get("blockReason")
        cands = data.get("candidates") or []
        finish = (cands[0].get("finishReason") if cands else None) or ""
        parts = ((cands[0].get("content") or {}).get("parts") if cands else None) or []
        blocks = [_block_view(p, i) for i, p in enumerate(parts)]

        if finish == "MALFORMED_FUNCTION_CALL":
            note = (
                "Your last function call was malformed and was discarded. "
                "Re-issue it with valid JSON arguments."
            )
            blocks.append(Block("text", {"text": note}, text=note))
        if not blocks:
            note = (
                f"(no content returned; finishReason={finish or blocked or 'unknown'})"
            )
            blocks.append(Block("text", {"text": note}, text=note))

        tool_uses = [b for b in blocks if b.type == "tool_use"]
        if blocked or finish in BLOCKED_FINISH:
            stop = "refusal"
            self.log(f"llm: gemini blocked ({blocked or finish})")
        elif tool_uses:
            stop = "tool_use"
        elif finish == "MAX_TOKENS":
            stop = "max_tokens"
        else:
            stop = "end_turn"

        return make_reply(blocks, stop, usage)
