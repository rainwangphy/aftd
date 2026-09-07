"""Agent scaffolding: a manual tool-calling loop with hard budgets.

Every agent finishes by *calling a tool*, never by writing prose we then have to
parse. Terminal tools do the real work (elaborate the proof, insert the nodes)
and can refuse -- a rejected submission comes back as a tool result and the agent
keeps working, which is what turns "the model claims it proved it" into "Lean
accepted it".
"""

from __future__ import annotations

import json
import time
import traceback
from dataclasses import dataclass, field
from typing import Any, Callable, Sequence

from ..config import Config, ModelSpec
from ..llm import LLM, Reply
from ..store import Store


@dataclass
class ToolOutcome:
    content: str
    done: bool = False  # terminates the loop
    result: Any = None  # structured payload handed back to the caller
    is_error: bool = False


@dataclass
class Tool:
    name: str
    description: str
    schema: dict
    fn: Callable[[dict], ToolOutcome]

    def spec(self) -> dict:
        return {
            "name": self.name,
            "description": self.description,
            "input_schema": self.schema,
        }


@dataclass
class AgentRun:
    ok: bool
    result: Any = None
    reason: str = ""
    turns: int = 0
    tool_calls: list[tuple[str, dict]] = field(default_factory=list)
    text: str = ""
    elapsed: float = 0.0


class Agent:
    """Base class. Subclasses provide a name, a system prompt and a tool set."""

    name = "agent"

    def __init__(
        self,
        cfg: Config,
        spec: ModelSpec,
        llm: LLM,
        store: Store,
        log: Callable[[str], None] | None = None,
    ):
        self.cfg = cfg
        self.spec = spec
        self.llm = llm
        self.store = store
        self.log = log or (lambda m: None)
        self.tool_calls: list[tuple[str, dict]] = []

    # ----------------------------------------------------------- to override
    def system_prompt(self) -> str:
        raise NotImplementedError

    def tools(self) -> list[Tool]:
        raise NotImplementedError

    # ------------------------------------------------------------- the loop
    def run(
        self,
        user_prompt: str,
        *,
        max_turns: int,
        node_id: str | None = None,
        extra_context: str = "",
    ) -> AgentRun:
        tools = self.tools()
        by_name = {t.name: t for t in tools}
        specs = [t.spec() for t in tools]
        messages: list[dict] = [{"role": "user", "content": user_prompt}]
        if extra_context:
            messages[0]["content"] = f"{user_prompt}\n\n{extra_context}"

        t0 = time.time()
        calls: list[tuple[str, dict]] = []
        # Visible to the tools themselves, not just to the caller: a terminal
        # tool that has to know whether the agent really looked something up
        # cannot find out any other way.
        self.tool_calls = calls
        nudges = 0
        last_text = ""
        # The turn budget is a hard cap, so it has to be *visible*: a model that
        # does not know it is running out keeps surveying and submits nothing,
        # and everything it worked out is discarded.
        terminal = ", ".join(
            t.name for t in tools if t.name.startswith(("submit", "report", "request"))
        )
        # Wide enough that the agent still has turns in hand when it first
        # submits: terminal tools can refuse, and the whole point of that is
        # that the agent fixes the problem and resubmits.
        warn_at = max(4, max_turns // 3)

        for turn in range(max_turns):
            reply: Reply = self.llm.call(
                spec=self.spec,
                system=self.system_prompt(),
                messages=messages,
                tools=specs,
                agent=self.name,
            )
            last_text = reply.text or last_text
            # Full content back, thinking blocks included.
            messages.append({"role": "assistant", "content": reply.message.content})

            if reply.stop_reason == "refusal":
                return AgentRun(
                    False,
                    reason="model refused",
                    turns=turn + 1,
                    tool_calls=calls,
                    text=last_text,
                    elapsed=time.time() - t0,
                )

            if not reply.tool_uses:
                if reply.stop_reason == "max_tokens":
                    messages.append(
                        {
                            "role": "user",
                            "content": "Your reply was cut off. Be more concise and "
                            "continue -- finish by calling a tool.",
                        }
                    )
                    continue
                nudges += 1
                if nudges > 2:
                    return AgentRun(
                        False,
                        reason="agent stopped without submitting",
                        turns=turn + 1,
                        tool_calls=calls,
                        text=last_text,
                        elapsed=time.time() - t0,
                    )
                messages.append(
                    {
                        "role": "user",
                        "content": f"You must finish by calling one of: {terminal}. "
                        f"Do that now.",
                    }
                )
                continue

            results = []
            finished: ToolOutcome | None = None
            for tu in reply.tool_uses:
                tool = by_name.get(tu.name)
                calls.append((tu.name, dict(tu.input)))
                if tool is None:
                    out = ToolOutcome(f"No such tool: {tu.name}", is_error=True)
                else:
                    try:
                        out = tool.fn(dict(tu.input))
                    except Exception as e:  # a tool bug must not kill the run
                        self.log(f"{self.name}: tool {tu.name} raised: {e}")
                        self.store.log(
                            self.name,
                            "tool_error",
                            node_id,
                            tool=tu.name,
                            error=str(e),
                            tb=traceback.format_exc()[-2000:],
                        )
                        out = ToolOutcome(f"Tool error: {e}", is_error=True)
                self.store.log(
                    self.name,
                    "tool_call",
                    node_id,
                    tool=tu.name,
                    input=_trim(tu.input),
                    output=out.content[:2000],
                    done=out.done,
                )
                results.append(
                    {
                        "type": "tool_result",
                        "tool_use_id": tu.id,
                        "content": out.content or "(no output)",
                        **({"is_error": True} if out.is_error else {}),
                    }
                )
                if out.done and finished is None:
                    finished = out

            left = max_turns - turn - 1
            if terminal and 0 < left <= warn_at:
                results.append(
                    {
                        "type": "text",
                        "text": (
                            f"[budget] LAST TURN. Call {terminal} now with the best you have."
                            if left == 1
                            else f"[budget] {left} of {max_turns} turns left in this call. Stop "
                            f"surveying and converge -- finish by calling {terminal}, leaving "
                            f"yourself a turn or two in hand in case the submission is "
                            f"refused and you have to fix it. Anything not submitted when "
                            f"the budget runs out is discarded."
                        ),
                    }
                )

            messages.append({"role": "user", "content": results})
            if finished is not None:
                return AgentRun(
                    True,
                    result=finished.result,
                    reason="submitted",
                    turns=turn + 1,
                    tool_calls=calls,
                    text=last_text,
                    elapsed=time.time() - t0,
                )

        return AgentRun(
            False,
            reason=f"turn budget exhausted ({max_turns})",
            turns=max_turns,
            tool_calls=calls,
            text=last_text,
            elapsed=time.time() - t0,
        )


def _trim(obj: Any, limit: int = 1500) -> Any:
    s = json.dumps(obj, default=str)
    return json.loads(s) if len(s) <= limit else {"_truncated": s[:limit]}
