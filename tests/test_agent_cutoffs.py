"""An agent whose replies keep getting cut off at max_tokens stops early.

2026-11-02: a DeepSeek prover thought through 17 replies of 48000 tokens on one
statement, calling no tool, until its turn budget ran out two hours later.
"""
from __future__ import annotations

import sys
import types

from aftd.agents.base import Agent, Tool, ToolOutcome
from aftd.config import ModelSpec
from aftd.llm import Reply

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"  ({detail})" if detail else ""))
    if not cond:
        FAILS += 1


class _Store:
    def log(self, *a, **kw):
        pass


class CutLLM:
    """Replies with nothing but a cut-off text block, or tool calls from a script."""

    def __init__(self, script):
        self.script = list(script)
        self.calls = 0

    def call(self, **kw):
        self.calls += 1
        step = self.script.pop(0) if self.script else "cut"
        usage = types.SimpleNamespace(input_tokens=0, output_tokens=0,
                                      cache_read_input_tokens=0,
                                      cache_creation_input_tokens=0)
        if step == "cut":
            content = [types.SimpleNamespace(type="text", text="thinking...")]
            uses, stop = [], "max_tokens"
        else:
            tu = types.SimpleNamespace(type="tool_use", id=f"tu{self.calls}",
                                       name=step, input={})
            content, uses, stop = [tu], [tu], "tool_use"
        msg = types.SimpleNamespace(content=content, stop_reason=stop, usage=usage)
        return Reply(message=msg, text="", tool_uses=uses, stop_reason=stop, usage=usage)


class Dummy(Agent):
    name = "dummy"

    def system_prompt(self) -> str:
        return ""

    def tools(self) -> list[Tool]:
        return [
            Tool("look", "", {"type": "object"}, lambda i: ToolOutcome("ok")),
            Tool("submit", "", {"type": "object"}, lambda i: ToolOutcome("done", done=True)),
        ]


def run(script, max_turns=40):
    llm = CutLLM(script)
    agent = Dummy(None, ModelSpec(max_tokens=48000), llm, _Store())
    return agent._run("go", max_turns=max_turns), llm


def main() -> int:
    print("[1] cut off every turn: stops at the cap, not the turn budget")
    r, llm = run([])
    check("not ok", not r.ok)
    check(f"stopped after {Agent.max_cutoffs} calls", llm.calls == Agent.max_cutoffs,
          f"{llm.calls} calls")
    check("reason names the cutoffs", "max_tokens" in r.reason, r.reason)

    print("[2] cutoffs between tool calls still count, per call")
    r, llm = run(["cut", "look", "cut", "look", "cut", "submit"])
    check("stopped at the third cutoff", llm.calls == 5 and not r.ok, f"{llm.calls} calls")

    print("[3] fewer cutoffs than the cap: the agent finishes")
    r, llm = run(["cut", "look", "cut", "submit"])
    check("ok", r.ok, r.reason)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
