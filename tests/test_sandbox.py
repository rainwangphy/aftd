"""Agents' Python runs sandboxed: it computes, and it cannot reach the network,
the user's files or the keys, or outlive its limits.

Run with `python3 tests/test_sandbox.py` (needs bubblewrap; no Lean, no API).
The interpreter is `$AFTD_COMPUTE_PYTHON`, or this one.
"""

from __future__ import annotations

import os
import sys
import tempfile
import time
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.agents.tools import compute_tool
from aftd.config import Config
from aftd.kb import Store
from aftd.kb.memory import Memory
from aftd.sandbox import run_python, unavailable

FAILS = 0
ROOT = Path(__file__).resolve().parent.parent
PY = os.environ.get("AFTD_COMPUTE_PYTHON") or sys.executable


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def run(code: str, **kw):
    kw.setdefault("timeout", 30)
    return run_python(code, python=PY, **kw)


def main() -> int:
    why = unavailable(PY)
    if why:
        print(f"SKIP: {why}")
        return 0

    print("[1] it computes")
    r = run("print(sum(range(10)))")
    check("a script runs and its output comes back", r.ok and r.stdout.strip() == "45", r.report())
    r = run("import sys; sys.exit(3)")
    check("a failing script is reported as failed", not r.ok and r.returncode == 3, r.report())
    r = run("raise ValueError('boom')")
    check("with its traceback", "ValueError: boom" in r.stderr and not r.error, r.report())

    print("\n[2] it is shut in")
    r = run("import socket\n"
            "try:\n socket.create_connection(('1.1.1.1', 53), timeout=3); print('connected')\n"
            "except OSError as e: print('blocked', e)")
    check("no network", r.stdout.startswith("blocked"), r.report())
    secret = ROOT / "aftd.config.json"
    r = run(f"import os\n"
            f"for p in [{str(secret)!r}, {str(ROOT / 'api_keys')!r}, {str(Path.home())!r}]:\n"
            f"    print(p, os.path.exists(p))")
    check("the user's files and keys are not there",
          r.ok and "True" not in r.stdout, r.report())
    r = run("open('/usr/aftd_probe', 'w')")
    check("the system is read-only", not r.ok and ("Read-only" in r.stderr or "denied" in r.stderr),
          r.report())
    r = run("open('scratch.txt', 'w').write('x' * 10); print(open('scratch.txt').read())")
    check("its own working directory is writable", r.ok and r.stdout.strip() == "x" * 10, r.report())
    os.environ["AFTD_TEST_SECRET"] = "sk-test"
    r = run("import os; print(sorted(k for k in os.environ if 'SECRET' in k or 'KEY' in k))")
    check("the environment is cleared", r.ok and r.stdout.strip() == "[]", r.report())

    print("\n[3] it is bounded")
    t0 = time.monotonic()
    r = run("while True: pass", timeout=3)
    check("an endless loop is killed at the wall-clock limit",
          r.timed_out and not r.ok and time.monotonic() - t0 < 15, r.report())
    r = run("import subprocess\nsubprocess.Popen(['sleep', '300'])\nwhile True: pass", timeout=3)
    time.sleep(0.5)
    left = os.popen("ps -eo args | grep -c '^sleep 300$'").read().strip()
    check("and its children die with it", r.timed_out and left == "0", f"{r.report()} left={left}")
    r = run("b = bytearray(2 * 1024**3); b[::4096] = b'x' * len(b[::4096]); print('allocated')",
            mem_mb=512)
    check("memory is capped", not r.ok and "allocated" not in r.stdout, r.report())
    r = run("import threading, time\n"
            "ts = [threading.Thread(target=time.sleep, args=(0.5,)) for _ in range(400)]\n"
            "[t.start() for t in ts]; [t.join() for t in ts]; print('400 threads')", mem_mb=2048)
    check("but a thread per core of this machine is not mistaken for memory",
          r.ok and "400 threads" in r.stdout, r.report())
    r = run("print('x' * 5_000_000)")
    check("a flood of output is cut, not kept whole", len(r.stdout) <= 200_000, str(len(r.stdout)))

    print("\n[4] the agents' tool")
    cfg = Config()
    check("no compute environment configured: no tool", compute_tool(None, cfg, agent="a") is None)
    cfg.compute_python, cfg.compute_timeout = PY, 30
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    memory = Memory(cfg, store)
    tool = compute_tool(memory, cfg, agent="proposer", topic="graphs")
    out = tool.fn({"question": "triangles in K4", "code": "from itertools import combinations\n"
                   "print(len(list(combinations(range(4), 3))))"})
    aid = int(out.content.split("experiment ")[1].split(";")[0])
    row = memory.attempt(aid)
    check("a run is recorded as an experiment, with its id given back",
          row and row["kind"] == "experiment" and row["agent"] == "proposer"
          and row["outcome"] == "ok" and row["meta"]["language"] == "python"
          and "4" in row["meta"]["output"], str(row))
    bad = Config()
    bad.compute_python = "/nonexistent/python"
    check("a missing interpreter: no tool, rather than a broken one",
          compute_tool(memory, bad, agent="a") is None)
    check("and the sandbox says why", "does not exist" in unavailable("/nonexistent/python"))

    print("\n[5] the agents are told")
    from aftd.agents.proposer import Proposer
    from aftd.agents.prover import Prover
    for label, py in (("configured", PY), ("not configured", "")):
        c = Config()
        c.compute_python = py
        on = bool(py)
        for cls in (Proposer, Prover):
            sp = cls.system_prompt(types.SimpleNamespace(cfg=c))
            check(f"{cls.__name__}, compute {label}: the system prompt "
                  f"{'teaches' if on else 'does not mention'} it",
                  ("## Computing" in sp and "`geng`" in sp and "PySAT" in sp) == on)
    sp = Prover.system_prompt(types.SimpleNamespace(cfg=cfg))
    check("the agents are told to compute only when the answer changes what they do",
          "Compute only when the answer would change what you do next" in sp)
    check("and the Prover not to doubt a published theorem",
          "A `literature` statement formalizes a published theorem: prove it." in sp)
    from aftd.agents.prover import _provenance_line
    lit = types.SimpleNamespace(meta={"provenance": "literature", "source": "arXiv:1 Prop 2"})
    check("the Prover's task says where the statement comes from",
          "a published theorem (arXiv:1 Prop 2)" in _provenance_line(lit)
          and "nobody has checked" in _provenance_line(types.SimpleNamespace(
              meta={"provenance": "original"})))
    capped = compute_tool(memory, cfg, agent="prover", max_runs=2)
    outs = [capped.fn({"question": "q", "code": "print(1)"}) for _ in range(3)]
    check("an agent call has a limited number of runs",
          not outs[0].is_error and not outs[1].is_error and outs[2].is_error
          and "2 runs are the limit" in outs[2].content, outs[2].content)
    check("and the tool says so up front", "at most 2 runs in this call" in capped.description)

    print("\n[6] the operator's `aftd compute`, and questions in `aftd add`")
    import argparse
    from aftd import cli
    from aftd.kb import Store as _Store
    script = Path(tempfile.mkdtemp()) / "search.py"
    script.write_text("import networkx as nx\nprint(nx.number_of_nodes(nx.petersen_graph()))\n")
    cfg.db_path = Path(tempfile.mkdtemp()) / "kb.sqlite3"
    rc = cli.cmd_compute(argparse.Namespace(script=str(script), question="order of Petersen",
                                            about="", topic="graphs", channel="computation",
                                            agent="operator:claude", timeout=60, mem_mb=0,
                                            threads=0), cfg)
    st = _Store(cfg.db_path)
    row = st.conn.execute("SELECT id, agent, kind, meta FROM attempts").fetchone()
    check("`aftd compute` runs in the sandbox and records the run, by the operator",
          rc == 0 and row and row[1] == "operator:claude" and row[2] == "experiment"
          and '"language": "python"' in row[3], str(row))
    orig = {"kind": "theorem", "provenance": "original", "axis": "new_setting", "baseline": "b",
            "delta": "d"}
    check("an original question without a pattern is refused",
          "names the `pattern`" in cli._question_refusal(dict(orig), {"provenance": "original"}, st))
    check("an unknown pattern is refused",
          "is not one of" in cli._question_refusal(dict(orig), {"provenance": "original",
                                                                "pattern": "vibes"}, st))
    check("evidence that was never computed is refused",
          "not a recorded experiment" in cli._question_refusal(
              {**orig, "evidence_ids": [999]}, {"provenance": "original", "pattern": "small_cases"}, st))
    meta = {"provenance": "original", "pattern": "small_cases"}
    check("a question with its pattern and a real experiment goes through",
          cli._question_refusal({**orig, "evidence_ids": [row[0]]}, meta, st) == ""
          and meta["evidence_ids"] == [row[0]])
    check("a lemma needs no pattern",
          cli._question_refusal({"kind": "theorem"}, {"provenance": "lemma"}, st) == "")
    check("nor a piece of a list entry",
          cli._question_refusal({**orig, "open_problem": "OP-1"}, {"provenance": "original"}, st) == "")

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
