"""Research threads: a hard question kept up across days, its journal, its
ladder, and the mechanical rules that close and pause it.

Run with `python3 tests/test_threads.py` (no Lean, no API key, no network).
"""

from __future__ import annotations

import io
import os
import sys
import tempfile
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.cli import main as cli_main  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.kb import OpenProblems, Store  # noqa: E402
from aftd.kb.memory import Memory  # noqa: E402
from aftd.kb.threads import Threads, brief  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def theorem(store, name, status="stated", **meta):
    return store.add_node(name=name, kind="theorem", topic="graph_theory",
                          statement=f"theorem {name} : True", informal=f"{name} holds.",
                          status=status, meta=meta)


def prove(store, n):
    store.update(n.id, status="proved", proof=":= trivial")


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-threads-"))
    store = Store(tmp / "kb.sqlite3")
    th = Threads(store, stall_sessions=2)

    goal = theorem(store, "wild_number_eq", provenance="original", assigned_prover="claude",
                   pattern="small_cases")
    lemma = theorem(store, "wild_number_le")
    store.add_edge(lemma.id, goal.id)
    old = theorem(store, "old_fact", status="proved")
    store.add_edge(old.id, goal.id)

    try:
        th.open("wild_number_eq", why="")
        check("opening needs a reason", False)
    except ValueError:
        check("opening needs a reason", True)
    try:
        th.open("old_fact", why="x")
        check("a proved theorem is not a thread's goal", False)
    except ValueError:
        check("a proved theorem is not a thread's goal", True)

    t = th.open("wild_number_eq", why="the paper's conjecture, n <= 12 computed", agent="t",
                day="2026-10-16")
    check("a thread is RT-n", t.ref == f"RT-{t.id}" and th.get(t.ref).goal == "wild_number_eq")
    try:
        th.open("wild_number_eq", why="again")
        check("one live thread per goal", False)
    except ValueError:
        check("one live thread per goal", True)

    names = {n.name for n in th.ladder(t)}
    check("the ladder: the goal and the unproved steps beneath it, not old proved facts",
          names == {"wild_number_eq", "wild_number_le"}, str(names))
    extra = theorem(store, "wild_number_three", thread=t.ref)
    check("a node added for the thread is on its ladder",
          "wild_number_three" in {n.name for n in th.ladder(t)})

    check("today: the thread nobody has worked yet", [x.ref for x in th.today(2, day="2026-10-17")] == [t.ref])
    try:
        th.record_session(t.ref, tried="", found="", next="")
        check("a session says what it tried and what comes next", False)
    except ValueError:
        check("a session says what it tried and what comes next", True)

    prove(store, extra)
    _, gained, what = th.record_session(t.ref, tried="n = 3 by decide", found="done",
                                        next="the bound for n = 4", day="2026-10-17")
    check("a session reports what became proved since the last one",
          gained == ["wild_number_three"] and what == "", f"{gained} {what!r}")
    check("worked today: not today's turn again", th.today(2, day="2026-10-17") == [])
    check("the next day it is", [x.ref for x in th.today(2, day="2026-10-18")] == [t.ref])

    _, gained, what = th.record_session(t.ref, tried="induction", found="nothing",
                                        next="try the counting bound", day="2026-10-18")
    check("one stalled session does not pause it", gained == [] and what == ""
          and th.get(t.ref).status == "active")
    _, _, what = th.record_session(t.ref, tried="counting", found="nothing", next="x",
                                   day="2026-10-19")
    check("stall_sessions stalled sessions in a row pause it",
          th.get(t.ref).status == "paused" and what.startswith("paused"), what)
    check("a paused thread is not worked", th.today(2, day="2026-10-20") == [])
    th.resume(t.ref, "a new lemma in the knowledge base", day="2026-10-20")
    check("resumed, it is active and its stall count starts over",
          th.get(t.ref).status == "active" and th.stalled_sessions(th.get(t.ref)) == 0)

    lines = "\n".join(brief(th, th.get(t.ref), Memory(None, store)))
    check("the brief carries the journal's last next step and the ladder",
          "next: try the counting bound" in lines and "`wild_number_le`" in lines
          and "Proved for the thread: `wild_number_three`" in lines, lines[:600])

    prove(store, goal)
    closed = th.refresh(day="2026-10-21")
    check("a thread whose goal is proved closes itself",
          [x.ref for x, _ in closed] == [t.ref] and th.get(t.ref).status == "closed"
          and th.get(t.ref).status_note.startswith("solved"))

    # Candidates: a list entry's main statement kept for Claude Code, with a
    # proved partial beneath it, before a bare posed question; parked ones never.
    ops = OpenProblems(store)
    p = ops.add(title="Rich colourings", statement="s", source="arXiv:2610.1", topic="graph_theory",
                tractability=4, interest=5, origin="stated")
    main_stmt = theorem(store, "rich_colouring_exists", provenance="original",
                        open_problem_role="statement", open_problem_id=p.id,
                        assigned_prover="claude")
    part = theorem(store, "rich_colouring_small", status="proved", provenance="original")
    store.add_edge(part.id, main_stmt.id)
    theorem(store, "posed_question", provenance="original", pattern="generalize")
    theorem(store, "parked_question", provenance="original", pattern="generalize", parked=True)
    cands = [n.name for n, _ in th.candidates()]
    check("candidates: the list entry with a proved step first, parked ones never",
          cands[:2] == ["rich_colouring_exists", "posed_question"] and "parked_question" not in cands,
          str(cands))

    # The CLI, end to end on a config pointing at this database.
    cfg_path = tmp / "aftd.config.json"
    cfg_path.write_text('{"db_path": "%s", "log_dir": "%s"}' % (tmp / "kb.sqlite3", tmp / "logs"))
    os.environ["AFTD_DAY"] = "2026-10-22"

    def cli(*argv) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf):
            rc = cli_main(["--config", str(cfg_path), *argv])
        return rc, buf.getvalue()

    rc, out = cli("thread", "open", "rich_colouring_exists", "--why", "main question of OP")
    check("aftd thread open", rc == 0 and "opened RT-" in out, out)
    ref = out.split("opened ")[1].split()[0]
    rc, out = cli("thread", "today")
    check("aftd thread today shows the brief and the free slots",
          rc == 0 and ref in out and "Free slots: 2" in out and "posed_question" in out, out[:800])
    rc, out = cli("thread", "log", ref, "--tried", "a", "--found", "b", "--next", "c")
    check("aftd thread log", rc == 0 and "session recorded" in out, out)
    rc, out = cli("thread", "close", ref, "--why", "a known result settles it")
    check("aftd thread close", rc == 0 and "closed" in out
          and Threads(Store(tmp / "kb.sqlite3")).get(ref).status == "closed", out)
    cfg = Config.load(cfg_path)
    check("config knows the thread limits", cfg.thread_max_active == 3 and cfg.thread_per_day == 2)

    print("ALL PASS" if not FAILS else f"{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


def test_threads() -> None:
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
