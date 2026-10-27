"""Recall: memory read by code over a read-only database, answers cited and checked.

Run with `python3 tests/test_recall.py` (no Lean, no API: the models are scripted).
"""

from __future__ import annotations

import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.recall import MemoryRecall, Recall, Workspace
from aftd.agents.tools import memory_ask_tool, memory_ask_tools
from aftd.config import Config
from aftd.kb import Store
from aftd.kb.memory import Memory

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


class ScriptedLLM:
    """The Recaller's turns come from `turns` (tool name, input); sub-calls from `sub`."""

    def __init__(self, turns, sub=None):
        self.turns = list(turns)
        self.sub = sub or (lambda prompt: "none")
        self.calls: list[str] = []
        self.results: list[list[dict]] = []

    def call(self, *, spec, system, messages, tools=None, agent="?", max_retries=5):
        self.calls.append(agent)
        if agent == "recall.sub":
            text = self.sub(messages[0]["content"])
            return types.SimpleNamespace(text=text, tool_uses=[], stop_reason="end_turn",
                                         message=types.SimpleNamespace(content=text))
        last = messages[-1]["content"]
        if isinstance(last, list):
            self.results.append(last)
        if not self.turns:
            raise RuntimeError("script exhausted")
        name, inp = self.turns.pop(0)
        tu = types.SimpleNamespace(id=f"t{len(self.calls)}", name=name, input=inp)
        return types.SimpleNamespace(text="", tool_uses=[tu], stop_reason="tool_use",
                                     message=types.SimpleNamespace(content="..."))

    def last_result(self) -> str:
        return "\n".join(r.get("content", "") for r in self.results[-1]
                         if r.get("type") == "tool_result")


def setup():
    tmp = Path(tempfile.mkdtemp())
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    store = Store(cfg.db_path)
    mem = Memory(cfg, store)
    fp = mem.record_verdict(
        verdict="false_claimed", kind="theorem",
        statement="theorem sun (F : Finset (Finset ℕ)) : True", name="sunflower_bound",
        informal="Erdős–Rado sunflower bound", topic="combinatorics",
        evidence="counterexample on Fin 7")
    store.log("prover", "tool_call", None, tool="lean_check", input={"code": "example"},
              output="error: unknown identifier", done=False)
    lo = hi = store.conn.execute("SELECT MAX(id) FROM events").fetchone()[0]
    a1 = mem.record_attempt(kind="prove", outcome="failed", name="sunflower_bound",
                            fingerprint=fp, agent="prover", approach="induction on k",
                            meta={"events": [lo, hi], "topic": "combinatorics"})
    return cfg, store, mem, fp, a1


def main() -> int:
    cfg, store, mem, fp, a1 = setup()

    print("[1] the REPL reads the database and cannot write it")
    ws = Workspace(cfg.db_path, query=lambda p: "sub:" + p[:5], rows=3, out_chars=400,
                   cell_seconds=0.5, subcalls=2, sub_chars=50)
    out = ws.run("rows = sql('SELECT id, kind FROM attempts')\nlen(rows)")
    check("sql returns rows and a bare last expression is shown", out.strip() == "1", out)
    out = ws.run("sql(\"INSERT INTO topics (name) VALUES ('x')\")")
    check("a write is refused", "readonly" in out or "read-only" in out, out)
    out = ws.run("rows")
    check("variables persist between cells", "prove" in out, out)
    out = ws.run("sql('SELECT id FROM events UNION ALL SELECT id FROM events "
                 "UNION ALL SELECT id FROM events UNION ALL SELECT id FROM events')")
    check("more rows than allowed are cut, and it says so", "more than 3 rows" in out, out)
    check("trail shows the run's tool calls", "unknown identifier" in ws.ns["trail"](a1))
    check("an attempt without a trail says so",
          "no attempt" in ws.ns["trail"](a1 + 99))

    print("[2] the REPL keeps accidents one step away")
    out = ws.run("import os")
    check("import outside the allow-list refused", "ImportError" in out, out)
    out = ws.run("import re, json\nprint(re.sub('a', 'b', 'aa'))")
    check("allowed imports work", out.strip() == "bb", out)
    out = ws.run("open('/etc/passwd')")
    check("open is not there", "NameError" in out, out)
    out = ws.run("while True:\n    pass")
    check("a runaway loop is stopped", "TimeoutError" in out, out)
    out = ws.run("print('x' * 1000)")
    check("long output is cut", "output cut at 400" in out, out)
    out = ws.run("x = ().__class__.__base__.__subclasses__()")
    check("dunder attributes refused before running", out.startswith("Refused") and
          "x" not in ws.ns, out)
    out = ws.run("g = (i for i in [1])\ng.gi_frame.f_back")
    check("frame attributes refused", out.startswith("Refused") and "gi_frame" in out, out)
    out = ws.run("getattr(sql, '__self__')")
    check("getattr is not there", "NameError" in out, out)
    out = ws.run("print(__builtins__)")
    check("dunder names refused", out.startswith("Refused"), out)
    out = ws.run("raise SystemExit")
    check("SystemExit is caught, not raised", "SystemExit" in out, out)

    print("[3] sub-calls are budgeted")
    out = ws.run("print(llm_query('hello'))")
    check("llm_query answers", "sub:hello" in out, out)
    out = ws.run("print(llm_query('y' * 60))")
    check("an over-long prompt is refused", "split it into chunks" in out, out)
    out = ws.run("print(llm_query_batched(['a', 'b']))")
    check("the budget stops a batch that would exceed it", "sub-call budget" in out, out)
    ws.close()

    print("[4] the Recaller answers with checked citations")
    llm = ScriptedLLM([
        ("python", {"code": "print(sql('SELECT id, approach FROM attempts'))"}),
        ("submit_recall", {"found": True, "answer": "Tried by induction (#999).",
                           "cites": []}),
        ("submit_recall", {"found": True, "answer": "Nothing cited.", "cites": []}),
        ("submit_recall", {"found": True, "answer": f"Tried by induction on k (#{a1}); "
                           f"the statement was reported false.", "cites": [fp]}),
    ])
    rec = MemoryRecall(cfg, store, llm)
    got = rec.ask("Has the sunflower bound been tried?", topic="combinatorics")
    check("an answer comes back", isinstance(got, Recall) and got.found, repr(got))
    check("it cites the attempt in its text and the fingerprint it named",
          got is not None and got.cites == [fp, f"#{a1}"], repr(got and got.cites))
    joined = "\n".join(str(r) for r in llm.results)
    check("a citation that does not exist is refused", "#999" in joined and
          "not in memory" in joined, joined[-500:])
    check("found without citations is refused", "nothing is cited" in joined)
    check("the REPL output reached the model", "induction on k" in joined)

    untried = "0123456789abcdef0123"
    store.add_node(name="sunflower_untried", kind="theorem", topic="combinatorics",
                   statement="theorem sunflower_untried : True", status="stated",
                   meta={"fingerprint": untried})
    top = store.conn.execute("SELECT MAX(id) FROM attempts").fetchone()[0]
    ev = 0
    while ev <= top:  # an event id that is no attempt's id
        store.log("prover", "tool_call", None, tool="kb_search", input={}, output="")
        ev = store.conn.execute("SELECT MAX(id) FROM events").fetchone()[0]
    llm.turns = [("submit_recall", {"found": True, "answer": f"Seen in event #{ev}.",
                                    "cites": [untried]}),
                 ("submit_recall", {"found": True, "answer": "Stated, never tried.",
                                    "cites": [untried]})]
    got = rec.ask("Was sunflower_untried tried?", use_cache=False)
    joined = "\n".join(str(r) for r in llm.results[-1:])
    check("an event id cited as #N is refused, and said to be an event",
          "is an event id" in joined, joined[-400:])
    check("a node's fingerprint with no memory row is a valid citation",
          got is not None and got.cites == [untried], repr(got and got.cites))

    print("[5] answers are reused while memory is unchanged")
    n = len(llm.calls)
    again = rec.ask("Has the  sunflower bound been tried?", topic="combinatorics")
    check("same question, same memory: from the cache, no call",
          again is not None and again.cached and len(llm.calls) == n)
    mem.record_attempt(kind="prove", outcome="failed", name="sunflower_bound",
                       fingerprint=fp, agent="prover", approach="pigeonhole")
    llm.turns = [("submit_recall", {"found": False, "answer": "", "cites": []})]
    fresh = rec.ask("Has the sunflower bound been tried?", topic="combinatorics")
    check("memory changed: asked again", fresh is not None and not fresh.cached
          and not fresh.found)

    print("[6] a reading cut off by the budget still gets to answer")
    llm.turns = [("python", {"code": "print(1)"}), ("python", {"code": "print(2)"}),
                 ("submit_recall_now", {"found": True, "answer": f"Partly read: #{a1}.",
                                        "cites": []})]
    late = rec.ask("cut short?", use_cache=False, max_turns=2)
    check("the debrief call's answer is kept", late is not None and late.found
          and late.cites == [f"#{a1}"], repr(late))
    check("the debrief call is told it is out of budget",
          "turn budget is spent" in str(llm.results[-1]))
    llm.turns = [("submit_recall", {"found": True, "answer": "#999", "cites": []}),
                 ("submit_recall_now", {"found": True, "answer": f"#{a1}", "cites": []})]
    late = rec.ask("refused, then cut short?", use_cache=False, max_turns=1)
    check("a refused submission does not use up the last chance",
          late is not None and late.cites == [f"#{a1}"], repr(late))

    print("[7] a failed recall is None, and the tool says so")
    llm.turns = []
    check("a model error gives None", rec.ask("anything else?", use_cache=False) is None)
    tool = memory_ask_tool(rec)
    out = tool.fn({"question": "anything else?"})
    check("memory_ask falls back to memory_search", out.is_error and
          "memory_search" in out.content, out.content)
    llm.turns = [("submit_recall", {"found": True, "answer": f"See #{a1}.", "cites": []})]
    out = tool.fn({"question": "what was tried on sunflowers?"})
    check("memory_ask renders the answer with sources",
          f"#{a1}" in out.content and "sources" in out.content, out.content)

    print("[8] agents get memory_ask when recall is on, capped per run")
    agent = types.SimpleNamespace(cfg=cfg, store=store, llm=llm, log=lambda m: None)
    cfg.memory_recall, cfg.memory_ask_per_run = False, 1
    check("off: no tool", memory_ask_tools(agent) == [])
    cfg.memory_recall = True
    tools = memory_ask_tools(agent, topic="combinatorics")
    check("on: one memory_ask tool", [t.name for t in tools] == ["memory_ask"])
    llm.turns = [("submit_recall", {"found": False, "answer": "", "cites": []})]
    first = tools[0].fn({"question": "a question nobody asked before"})
    second = tools[0].fn({"question": "and another"})
    check("the first question is answered", not first.is_error, first.content)
    check("past the cap it points to memory_search",
          second.is_error and "memory_search" in second.content, second.content)

    print("[9] a prefetched answer reaches the prover context until the next attempt")
    node = store.add_node(name="sunflower_three", kind="theorem", topic="combinatorics",
                          statement="theorem sunflower_three : True", status="stated")
    check("nothing asked: nothing shown", mem.prefetched_recall(node) == "")
    after = store.conn.execute("SELECT COALESCE(MAX(id), 0) FROM attempts WHERE node_id=?",
                               (node.id,)).fetchone()[0]
    store.log("recall", "prefetch", node.id, name=node.name, found=True,
              answer="#1 tried induction on k and stalled", cites=[1], after_attempt=after)
    shown = mem.prefetched_recall(node)
    check("the answer is shown", "induction on k" in shown, shown)
    mem.record_attempt(kind="prove", outcome="failed", node=node, agent="prover",
                       approach="something else")
    check("an attempt since the answer makes it stale", mem.prefetched_recall(node) == "")
    after = store.conn.execute("SELECT COALESCE(MAX(id), 0) FROM attempts WHERE node_id=?",
                               (node.id,)).fetchone()[0]
    store.log("recall", "prefetch", node.id, name=node.name, found=False, answer="",
              cites=[], after_attempt=after)
    check("an answer that found nothing is not shown", mem.prefetched_recall(node) == "")

    print(f"\n{'ALL PASS' if FAILS == 0 else f'{FAILS} FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
