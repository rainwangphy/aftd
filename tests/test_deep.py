"""Codex's deep queue (kb/inbox.py `deep_fill`, kind `deep`): the parked main
statements of open problems are kept waiting for Codex alone, before its other
items, a few at a time, each a bounded number of sessions apart. No Lean and
no API key needed.

Run with `python3 tests/test_deep.py`.
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import inbox as ib  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def node(store, name, status="stuck", **meta):
    return store.add_node(name=name, kind="theorem", topic="graph_theory",
                          statement=f"theorem {name} : True", informal=f"{name} holds.",
                          status=status, meta=meta)


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-deep-"))
    cfg = Config()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.cc_agents = ["claude", "codex"]
    cfg.codex_deep_open, cfg.codex_deep_sessions, cfg.codex_deep_retry_days = 2, 2, 3.0
    store = Store(cfg.db_path)
    inbox = ib.Inbox(store)

    for name in ("conj_a", "conj_b", "conj_c"):
        node(store, name, parked=True, open_problem_role="statement", open_problem="OP-1")
    node(store, "parked_lemma", parked=True)                      # no open problem's role
    node(store, "open_negation", parked=True, open_problem_role="negation")
    node(store, "being_proved", status="stated", open_problem_role="statement")

    print("1. filling")
    added = ib.deep_fill(store, cfg)
    check("two, the cap", len(added) == 2 and set(added) <= {"conj_a", "conj_b", "conj_c"}, str(added))
    check("full: nothing more", ib.deep_fill(store, cfg) == [])
    cfg2 = Config()
    cfg2.cc_agents = ["claude"]
    check("without Codex, none", ib.deep_fill(store, cfg2) == [])

    print("2. Codex's alone, and first")
    inbox.add("prove", "plain_lemma", why="handed up", priority=99)
    inbox.add("review_post", "a-post", why="new result", urgent=True)
    first = inbox.next(by="Claude Code", agent="claude")
    check("Claude Code takes the urgent review", first.kind == "review_post")
    second = inbox.next(by="Claude Code", agent="claude")
    check("then the prove item, never a deep one", second.kind == "prove")
    check("nothing more for Claude Code", inbox.next(by="Claude Code", agent="claude") is None)
    deep = inbox.next(by="Codex", agent="codex")
    check("Codex takes a deep item", deep is not None and deep.kind == "deep")
    check("Codex is due for a deep item at any hour", "urgent" in ib.session_due(
        inbox, cfg, busy=0, agent="codex"))
    check("Claude Code is not, for one", ib.session_due(inbox, cfg, busy=0, agent="claude") == "")

    print("3. sessions, apart")
    inbox.close(deep, "returned", "route X stops at the n=5 case")
    added = ib.deep_fill(store, cfg)
    check("the returned one does not come back at once",
          deep.ref not in added and len(added) == 1, str(added))
    later = time.time() + 4 * 86400
    for it in inbox.items():
        if it.kind == "deep":
            inbox.close(it, "returned", "no luck")
    again = ib.deep_fill(store, cfg, now=later)
    check("after the retry days, it is back", deep.ref in again, str(again))
    for it in inbox.items():
        if it.kind == "deep":
            inbox.close(it, "returned", "no luck again")
    check("after its last session, never again",
          deep.ref not in ib.deep_fill(store, cfg, now=later + 8 * 86400))
    store.update(store.by_name("conj_c").id, status="proved")
    check("a proved one is settled", ib.resolution(store, "deep", "conj_c") == "proved")

    print("\nALL PASSED" if not FAILS else f"\n{FAILS} FAILURE(S)")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
