"""What every backend promises: `call(...) -> Reply`.

The agent loop, the tool plumbing and the usage accounting are written against
this and nothing else, so none of them knows which provider is on the other end.
"""

from __future__ import annotations

import random
from dataclasses import dataclass
from typing import Any, Protocol, Sequence

from ..config import ModelSpec


@dataclass
class Reply:
    message: Any
    text: str
    tool_uses: list[Any]
    stop_reason: str | None
    usage: Any


class LLM(Protocol):
    def call(
        self,
        *,
        spec: ModelSpec,
        system: str | list[dict],
        messages: list[dict],
        tools: Sequence[dict] | None = None,
        agent: str = "?",
        max_retries: int = 5,
    ) -> Reply: ...


def backoff(attempt: int) -> float:
    """Seconds to wait before retry number `attempt`: exponential, jittered, capped."""
    return min(120, 2**attempt * 5) * (0.5 + random.random())
