"""The model clients, one per provider, behind a single `call(...) -> Reply`.

  base.py      the `Reply` / `LLM` contract every backend meets
  claude.py    Anthropic Messages API (streaming, adaptive thinking, prompt caching)
  rest.py      plumbing the stdlib-HTTP backends share
  gemini.py    Google Generative Language API (keeps Gemini 3's thoughtSignature)
  deepseek.py  DeepSeek's OpenAI-compatible Chat Completions API

`make_llm` is the only place the providers fork; nothing downstream -- the agent
loop, the tool plumbing, the usage accounting -- knows which one it is talking to.
"""

from __future__ import annotations

from . import claude, deepseek, gemini
from .base import LLM, Reply
from .claude import ClaudeLLM
from .deepseek import DeepSeekLLM
from .gemini import GeminiLLM

__all__ = ["LLM", "Reply", "estimate_cost", "make_llm"]

PROVIDERS = ("anthropic", "gemini", "deepseek")


def estimate_cost(
    model: str,
    input_tokens: int,
    output_tokens: int,
    cache_read: int = 0,
    cache_write: int = 0,
) -> float:
    """USD for one call's usage, priced by whichever provider serves `model`."""
    if model.startswith(("gemini", "gemma")):
        backend = gemini
    elif model.startswith("deepseek"):
        backend = deepseek
    else:
        backend = claude
    return backend.estimate_cost(
        model, input_tokens, output_tokens, cache_read, cache_write
    )


def make_llm(cfg, *, log=None, on_usage=None) -> LLM:
    """Build the client `cfg.provider` selects."""
    provider = getattr(cfg, "provider", "anthropic")
    if provider == "gemini":
        return GeminiLLM(cfg=cfg, log=log, on_usage=on_usage, timeout=getattr(cfg, "llm_timeout_s", 900.0))
    if provider == "deepseek":
        return DeepSeekLLM(cfg=cfg, log=log, on_usage=on_usage, timeout=getattr(cfg, "llm_timeout_s", 900.0))
    if provider != "anthropic":
        raise ValueError(
            f"unknown provider: {provider!r} (use {', '.join(map(repr, PROVIDERS))})"
        )
    return ClaudeLLM(refusal_fallback=cfg.refusal_fallback, log=log, on_usage=on_usage)
