"""The status page counts the day as its News entry does (kb/day.py), and a
release pushed again after a failed push shows as done."""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.config import Config  # noqa: E402
from aftd.daily import Daily  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import day as kbday  # noqa: E402
from aftd.status import _runs  # noqa: E402

DAY = "2026-10-27"


def test_counts_as_the_news_entry() -> None:
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        tmp = Path(t)
        store = Store(tmp / "kb.sqlite3")
        store.upsert_topic("graphs", "tcs", "Graphs")

        def add(name, kind="theorem", origin="proposer", daily=True, proved=True, axioms="propext"):
            n = store.add_node(name=name, kind=kind, topic="graphs", origin=origin,
                               statement=f"theorem {name} : True", status="stated",
                               meta={"daily": DAY} if daily else {})
            if proved:
                store.update(n.id, status="proved", axioms=axioms)
            return n

        old = add("old_lemma", origin="manager", daily=False, proved=False)
        add("yesterdays", daily=False)
        store.conn.execute("UPDATE nodes SET created_at = created_at - 3600")
        store.conn.commit()
        seq0 = store.conn.execute("SELECT MAX(proved_seq) FROM nodes").fetchone()[0]
        t0 = time.time() - 1

        add("a")                                            # proved, stated
        add("b", proved=False)                              # stated
        add("d", kind="def")                                # beside: a definition
        store.update(old.id, status="proved", axioms="propext")  # beside: an earlier lemma
        add("e", origin="operator:codex")                   # proved, stated (tagged daily)
        add("s", axioms="propext, sorryAx")                 # stated; its proof is not trusted
        add("g", origin="operator:codex", daily=False)      # beside: another session's lemma

        got = kbday.counts(store, DAY, t0, seq0)
        assert got == {"stated": 4, "stated_other": 2, "proved": 2, "proved_other": 4}, got

        # ... which is what the day's entry reports.
        cfg = Config()
        cfg.root, cfg.db_path, cfg.log_dir = tmp, tmp / "kb.sqlite3", tmp / "logs"
        d = Daily(cfg, log=lambda m: None, day=DAY)
        d.store, d.t0, d.seq0, d.proven = store, t0, seq0, set()
        d.problems = type("P", (), {"all": lambda self: [], "papers": lambda self, n: []})()
        d.tally()
        assert sorted(d.report.proved) == ["a", "e"], d.report.proved
        assert len([n for n in d.todays() if n.kind == "theorem"]) == got["stated"]


def runs_of(log: str) -> list[dict]:
    with tempfile.TemporaryDirectory(prefix="aftd-status-") as t:
        cfg = Config()
        cfg.log_dir = Path(t)
        (cfg.log_dir / "daily.log").write_text(log)
        start = time.mktime(time.strptime(f"{DAY} 19:59:00", "%Y-%m-%d %H:%M:%S"))
        return _runs(cfg, start, start + 3600 * 3)


FAILED = """=== 2026-10-27 20:00:00 step publish
driver: publishing
daily: publish failed
publish: not committed -- the public CI would fail on this:
driver: step publish exited 1 at 2026-10-27 20:03:53
driver: step publish exited 0
=== 2026-10-27 20:03:53 step explain
"""


def test_a_release_pushed_again_is_done() -> None:
    assert [r["state"] for r in runs_of(FAILED)] == ["failed"]
    again = FAILED + "=== 2026-10-27 20:31:00 publish by hand\ndaily: publish ok\n"
    assert [r["state"] for r in runs_of(again)] == ["done"]
    # A release that failed before its push stays failed, whatever came after.
    other = FAILED.replace("daily: publish failed\n", "daily: commit/push failed: x\n")
    assert [r["state"] for r in runs_of(other + "daily: publish ok\n")] == ["failed"]


if __name__ == "__main__":
    test_counts_as_the_news_entry()
    test_a_release_pushed_again_is_done()
    print("ALL PASSED")
