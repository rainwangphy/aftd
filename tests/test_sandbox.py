"""Agents' Python runs sandboxed: it computes, and it cannot reach the network,
the user's files or the keys, or outlive its limits.

Run with `python3 tests/test_sandbox.py` (needs bubblewrap; no Lean, no API).
The interpreter is `$AFTD_COMPUTE_PYTHON`, or the aftd-compute environment, or this
one; Sage is `$AFTD_SAGE_PYTHON` or the aftd-sage environment (skipped if missing).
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
ENVS = Path("/mnt/raid/data/rainwangphy/miniconda3/envs")
PY = (os.environ.get("AFTD_COMPUTE_PYTHON")
      or next((str(p) for p in [ENVS / "aftd-compute" / "bin" / "python"] if p.is_file()),
              sys.executable))
SAGE = os.environ.get("AFTD_SAGE_PYTHON") or str(ENVS / "aftd-sage" / "bin" / "python")


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def run(code: str, **kw):
    kw.setdefault("timeout", 30)
    return run_python(code, python=PY, **kw)


def main(sage: bool = True) -> int:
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

    if sage:  # under pytest these two are tests of their own
        engine_checks()
        sage_checks()

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


def engine_checks() -> None:
    """Which interpreter a run gets, without running Sage."""
    from aftd.agents.proposer import Proposer
    from aftd.sandbox import Engine, _command, engine, sage_configured

    print("\n[7] the Sage engine is chosen, not assumed")
    cfg = Config()
    cfg.compute_python, cfg.compute_timeout, cfg.compute_sage_timeout = PY, 60, 200
    e = engine(cfg)
    check("by default a run is plain Python in the compute environment",
          isinstance(e, Engine) and e.name == "python" and e.python == PY and e.timeout == 60
          and not e.sage, str(e))
    check("Sage not configured: a Sage run is refused, and says why",
          not sage_configured(cfg) and "compute_sage_python" in engine(cfg, "sage"))
    check("an unknown engine is refused", "unknown engine" in engine(cfg, "maple"))
    cfg.compute_sage_python = "/nonexistent/sage/bin/python"
    check("a Sage interpreter that is not there: refused",
          not sage_configured(cfg) and "does not exist" in engine(cfg, "sage"))
    cfg.compute_sage_python = PY  # any interpreter that exists; nothing is run
    e = engine(cfg, "Sage")
    check("configured: Sage runs use its interpreter and the longer timeout",
          isinstance(e, Engine) and e.sage and e.python == PY and e.timeout == 200, str(e))
    check("and an explicit timeout wins", engine(cfg, "sage", 15).timeout == 15)
    cfg.compute_sage_timeout = 30
    check("Sage never gets less time than a plain run", engine(cfg, "sage").timeout == 60)
    cmd = _command(Path(PY), Path("/tmp/w"), 2, sage=True)
    plain = _command(Path(PY), Path("/tmp/w"), 2)
    check("a Sage run gets its writable places in the sandbox's /tmp, a plain one does not",
          "DOT_SAGE" in cmd and cmd[cmd.index("DOT_SAGE") + 1].startswith("/tmp/")
          and "DOT_SAGE" not in plain)

    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    memory = Memory(cfg, store)
    tool = compute_tool(memory, cfg, agent="proposer")
    check("the tool offers the engine when Sage is configured",
          tool.schema["properties"]["engine"]["enum"] == ["python", "sage"]
          and "SageMath" in tool.description, str(tool.schema))
    sp = Proposer.system_prompt(types.SimpleNamespace(cfg=cfg))
    check("and the agents are told what Sage is for", 'engine: "sage"' in sp and "GAP" in sp)
    cfg.compute_sage_python = ""
    tool = compute_tool(memory, cfg, agent="proposer")
    check("but not when it is not", "engine" not in tool.schema["properties"]
          and "SageMath" not in tool.description)
    sp = Proposer.system_prompt(types.SimpleNamespace(cfg=cfg))
    check("nor are the agents told about it", 'engine: "sage"' not in sp)
    out = tool.fn({"question": "q", "code": "print(1)", "engine": "sage"})
    check("asked for anyway, the run is refused, not run as plain Python",
          out.is_error and "compute_sage_python" in out.content, out.content)
    import argparse
    from aftd import cli
    script = Path(tempfile.mkdtemp()) / "s.py"
    script.write_text("print(1)\n")
    rc = cli.cmd_compute(argparse.Namespace(script=str(script), question="q", about="", topic="",
                                            channel="computation", agent="operator:claude",
                                            timeout=0, mem_mb=0, threads=0, sage=True), cfg)
    check("and so is `aftd compute --sage`", rc == 1)




def sage_checks() -> None:
    """Sage itself, in the sandbox; skipped where its environment is missing."""
    print("\n[8] Sage runs in the sandbox")
    why = unavailable(SAGE)
    if why:
        print(f"  SKIP  {why}")
        return
    code = ("from sage.all import *\n"
            "import os\n"
            "G = graphs.PetersenGraph()\n"
            "print('petersen', sorted((str(f), e) for f, e in G.adjacency_matrix().charpoly().factor()))\n"
            "print('aut', G.automorphism_group().order())\n"
            "print('eig', sorted(matrix(QQ, [[2, 1], [1, 2]]).eigenvalues()))\n"
            "R = PolynomialRing(QQ, 'x'); x = R.gen()\n"
            "print('factor', sorted(str(f) for f, _ in (x**4 - 1).factor()))\n"
            "print('geng', len(list(graphs.nauty_geng('5 -c'))))\n"
            "print('home', os.path.exists(" + repr(str(Path.home())) + "))\n")
    r = run_python(code, python=SAGE, timeout=300, sage=True)
    check("`from sage.all import *` works, and Sage computes",
          r.ok and "[('x + 2', 4), ('x - 1', 5), ('x - 3', 1)]" in r.stdout
          and "aut 120" in r.stdout and "eig [1, 3]" in r.stdout
          and "['x + 1', 'x - 1', 'x^2 + 1']" in r.stdout and "geng 21" in r.stdout, r.report())
    check("still shut in: the user's home is not there", "home False" in r.stdout, r.report())


def test_engine_selection():
    """pytest: the engine choice (no Sage needed)."""
    global FAILS
    FAILS = 0
    engine_checks()
    assert FAILS == 0


def test_long_output_keeps_its_final_result():
    from aftd.sandbox import OUTPUT_LIMIT, _capture_output

    data = b"start\n" + b"x" * OUTPUT_LIMIT + b"\nfinal counterexample"
    captured = _capture_output(data)
    assert captured.startswith("start\n")
    assert captured.endswith("\nfinal counterexample")
    assert "[output truncated]" in captured
    assert len(captured) <= OUTPUT_LIMIT
    assert _capture_output(b"short output") == "short output"


def test_sandbox_long_output_keeps_its_final_result():
    import pytest
    if unavailable(PY):
        pytest.skip(unavailable(PY))
    r = run("print('start'); print('x' * 250000); print('final counterexample')")
    assert r.ok and r.stdout.startswith("start\n")
    assert r.stdout.endswith("final counterexample\n")


def test_sage_in_sandbox():
    """pytest: a Sage run, skipped where Sage or bubblewrap is missing."""
    import pytest
    global FAILS
    why = unavailable(SAGE)
    if why:
        pytest.skip(why)
    FAILS = 0
    sage_checks()
    assert FAILS == 0


def test_sandbox():
    """pytest: the whole script above (skipped where bubblewrap is missing)."""
    import pytest
    if unavailable(PY):
        pytest.skip(unavailable(PY))
    global FAILS
    FAILS = 0
    assert main(sage=False) == 0


if __name__ == "__main__":
    sys.exit(main())
