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
from typing import Any, Callable

from ..config import Config, ModelSpec
from ..kb import Store
from ..llm import LLM, Reply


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
    # The audit-log rows this run wrote: its raw trail of tool calls and
    # outputs, which memory points at rather than copies.
    events: tuple[int, int] = (0, 0)


class Agent:
    """Base class. Subclasses provide a name, a system prompt and a tool set."""

    name = "agent"
    # Replies cut off at max_tokens before any tool call, per call, before the
    # agent gives up. 2026-11-02: a DeepSeek prover spent two hours on one
    # statement, 17 replies of 48000 tokens of thinking and nothing submitted.
    max_cutoffs = 3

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

    def debrief_tool(self) -> Tool | None:
        """A non-terminal tool that records what was tried, or None.

        When the budget runs out without a terminal call, an agent that has
        one is asked once more, with only this tool, to say what it tried --
        otherwise everything it worked out in sixty turns is lost.
        """
        return None

    def debrief_note(self, tool_name: str) -> str:
        """What the last call is told when the budget ran out with nothing submitted."""
        return (f"[budget] The turn budget is spent and nothing was submitted. "
                f"Call {tool_name} now: what you tried, the exact step you are stuck "
                f"on, what you ruled out, which lemmas you wish existed. The next "
                f"attempt starts from this.")

    # ------------------------------------------------------------- the loop
    def _last_event(self) -> int:
        try:
            return int(self.store.conn.execute(
                "SELECT COALESCE(MAX(id), 0) FROM events").fetchone()[0])
        except Exception:
            return 0

    def run(
        self,
        user_prompt: str,
        *,
        max_turns: int,
        node_id: str | None = None,
    ) -> AgentRun:
        ev0 = self._last_event()
        out = self._run(user_prompt, max_turns=max_turns, node_id=node_id)
        out.events = (ev0 + 1, self._last_event())
        return out

    def _debrief(self, messages: list[dict], node_id: str | None, calls: list) -> None:
        """One last call, offering only the debrief tool. Failures are ignored."""
        tool = self.debrief_tool()
        if tool is None or any(name == tool.name for name, _ in calls):
            return
        note = {"type": "text", "text": self.debrief_note(tool.name)}
        last = messages[-1]
        if last["role"] == "user" and isinstance(last["content"], list):
            last["content"] = [*last["content"], note]
        elif last["role"] == "user":
            last["content"] = [{"type": "text", "text": str(last["content"])}, note]
        else:
            messages.append({"role": "user", "content": [note]})
        try:
            reply = self.llm.call(spec=self.spec, system=self.system_prompt(),
                                  messages=messages, tools=[tool.spec()], agent=self.name)
        except Exception as e:
            self.log(f"{self.name}: debrief call failed: {e}")
            return
        for tu in reply.tool_uses:
            if tu.name == tool.name:
                calls.append((tu.name, dict(tu.input)))
                try:
                    tool.fn(dict(tu.input))
                except Exception as e:
                    self.log(f"{self.name}: debrief tool raised: {e}")
                self.store.log(self.name, "tool_call", node_id, tool=tu.name,
                               input=_trim(tu.input), output="(debrief)", done=False)
                return

    def _run(
        self,
        user_prompt: str,
        *,
        max_turns: int,
        node_id: str | None = None,
    ) -> AgentRun:
        tools = self.tools()
        by_name = {t.name: t for t in tools}
        specs = [t.spec() for t in tools]
        messages: list[dict] = [{"role": "user", "content": user_prompt}]

        t0 = time.time()
        calls: list[tuple[str, dict]] = []
        # Visible to the tools themselves, not just to the caller: a terminal
        # tool that has to know whether the agent really looked something up
        # cannot find out any other way.
        self.tool_calls = calls
        nudges = 0
        cutoffs = 0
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
                    # Logged: the 2026-10 monthly report spent all 12 turns here,
                    # thinking, and its failure said only "turn budget exhausted".
                    self.log(f"{self.name}: turn {turn + 1} cut off at max_tokens "
                             f"({self.spec.max_tokens}) before any tool call")
                    cutoffs += 1
                    if cutoffs >= self.max_cutoffs:
                        self._debrief(messages, node_id, calls)
                        return AgentRun(
                            False,
                            reason=f"cut off at max_tokens {cutoffs} times",
                            turns=turn + 1,
                            tool_calls=calls,
                            text=last_text,
                            elapsed=time.time() - t0,
                        )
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
                    self._debrief(messages, node_id, calls)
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

        self._debrief(messages, node_id, calls)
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
