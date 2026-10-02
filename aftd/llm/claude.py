"""Anthropic backend: a thin, opinionated wrapper around the Messages API.

Defaults follow the current API: Claude Opus 5, adaptive thinking, an explicit
`effort` per agent, streaming (proof attempts routinely run long), and prompt
caching on the stable system+tools prefix. Server-side refusal fallbacks are
requested when available and silently dropped if the deployment rejects the beta.
"""

from __future__ import annotations

import time
from typing import Any, Callable, Sequence

try:
    import anthropic
except ImportError:  # optional: the Gemini and DeepSeek backends need no SDK
    anthropic = None

from ..config import ModelSpec
from .base import Reply, backoff

# USD per million tokens, for the run-cost readout only.
PRICES = {
    "claude-opus-5": (5.00, 25.00),
    "claude-opus-4-8": (5.00, 25.00),
    "claude-sonnet-5": (2.00, 10.00),
    "claude-haiku-4-5": (1.00, 5.00),
    "claude-fable-5-1": (10.00, 50.00),
}

REFUSAL_FALLBACK_BETA = "server-side-fallback-2026-07-01"


def estimate_cost(
    model: str,
    input_tokens: int,
    output_tokens: int,
    cache_read: int = 0,
    cache_write: int = 0,
) -> float:
    inp, out = PRICES.get(model, (5.0, 25.0))
    return (
        input_tokens * inp
        + cache_read * inp * 0.1
        + cache_write * inp * 1.25
        + output_tokens * out
    ) / 1_000_000


class ClaudeLLM:
    def __init__(
        self,
        *,
        refusal_fallback: bool = True,
        log: Callable[[str], None] | None = None,
        on_usage: Callable[[str, str, Any], None] | None = None,
    ):
        if anthropic is None:
            raise RuntimeError(
                "provider='anthropic' needs the `anthropic` package "
                "(pip install -r requirements.txt)"
            )
        self.client = anthropic.Anthropic(max_retries=4, timeout=1800.0)
        self._fallback_ok = refusal_fallback
        self.log = log or (lambda m: None)
        self.on_usage = on_usage or (lambda agent, model, usage: None)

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
        # Stable prefix -> cache the system block and the (fixed) tool list.
        sys_blocks = (
            [
                {
                    "type": "text",
                    "text": system,
                    "cache_control": {"type": "ephemeral", "ttl": "1h"},
                }
            ]
            if isinstance(system, str)
            else system
        )
        kwargs: dict[str, Any] = dict(
            model=spec.model,
            max_tokens=spec.max_tokens,
            system=sys_blocks,
            messages=messages,
            output_config={"effort": spec.effort},
        )
        if spec.thinking:
            kwargs["thinking"] = {"type": "adaptive"}
        if tools:
            t = [dict(x) for x in tools]
            t[-1]["cache_control"] = {"type": "ephemeral", "ttl": "1h"}
            kwargs["tools"] = t

        last_exc: Exception | None = None
        for attempt in range(max_retries):
            use_fallback = self._fallback_ok
            try:
                if use_fallback:
                    stream = self.client.beta.messages.stream(
                        betas=[REFUSAL_FALLBACK_BETA],
                        extra_body={"fallbacks": "default"},
                        **kwargs,
                    )
                else:
                    stream = self.client.messages.stream(**kwargs)
                with stream as s:
                    msg = s.get_final_message()
                break
            except anthropic.BadRequestError as e:
                text = str(e)
                if use_fallback and (
                    "fallback" in text.lower() or "beta" in text.lower()
                ):
                    self.log("llm: server-side refusal fallback unavailable; disabling")
                    self._fallback_ok = False
                    continue
                raise
            except (
                anthropic.RateLimitError,
                anthropic.APIConnectionError,
                anthropic.APITimeoutError,
            ) as e:
                last_exc = e
                delay = backoff(attempt)
                self.log(f"llm: {type(e).__name__}; retrying in {delay:.0f}s")
                time.sleep(delay)
            except anthropic.APIStatusError as e:
                if e.status_code < 500:
                    raise
                last_exc = e
                delay = backoff(attempt)
                self.log(f"llm: server error {e.status_code}; retrying in {delay:.0f}s")
                time.sleep(delay)
        else:
            raise RuntimeError(
                f"LLM call failed after {max_retries} attempts"
            ) from last_exc

        self.on_usage(agent, spec.model, msg.usage)
        if msg.stop_reason == "refusal":
            detail = getattr(msg, "stop_details", None)
            self.log(f"llm: refusal ({getattr(detail, 'category', None)})")
        text = "".join(b.text for b in msg.content if b.type == "text")
        tool_uses = [b for b in msg.content if b.type == "tool_use"]
        return Reply(
            message=msg,
            text=text,
            tool_uses=tool_uses,
            stop_reason=msg.stop_reason,
            usage=msg.usage,
        )
