"""Research compounding (kb/followup.py), the campaigns' order of goals with
follow-ups in it, and the agents' tool library (kb/tools.py). No Lean and no
API key needed.

Run with `python3 tests/test_followup.py`.
"""

from __future__ import annotations

import json
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.daemon import due_jobs  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import campaign as cp  # noqa: E402
from aftd.kb import followup as fu  # noqa: E402
from aftd.kb import tools as tl  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


def post(root: Path, slug: str, tier: str, date: str) -> None:
    d = root / "platform" / "web" / "blog"
    d.mkdir(parents=True, exist_ok=True)
    (d / f"{slug}.json").write_text(json.dumps({"slug": slug, "tier": tier, "date": date,
                                                "title": slug, "problem": {"ref": "OP-1"}}))


def main() -> int:
    tmp = Path(tempfile.mkdtemp())
    cfg = Config()
    cfg.root = tmp
    cfg.db_path = tmp / "kb.sqlite3"
    store = Store(cfg.db_path)
    now = time.mktime(time.strptime("2026-12-02 12:00", "%Y-%m-%d %H:%M"))

    print("1. Which result's follow-up is due")
    check("off by default", fu.next_due(cfg, now) is None)
    cfg.followup_per_day, cfg.followup_medium_days, cfg.followup_tries = 1, 7, 2
    check("nothing rated: none", fu.next_due(cfg, now) is None)
    post(tmp, "2026-11-01-old", "medium", "2026-11-01")
    post(tmp, "2026-11-30-med", "medium", "2026-11-30")
    post(tmp, "2026-12-01-low", "low", "2026-12-01")
    post(tmp, "2026-11-20-top", "top", "2026-11-20")
    check("a top result first, whatever its age", (fu.next_due(cfg, now) or {}).get("slug") == "2026-11-20-top")
    fu.mark_started(cfg, "2026-11-20-top", now)
    check("one a day", fu.next_due(cfg, now) is None)
    check("the next day: the top again (its note is not written)",
          (fu.next_due(cfg, now + 86400) or {}).get("slug") == "2026-11-20-top")
    fu.mark_started(cfg, "2026-11-20-top", now + 86400)
    check("tried twice: the newest medium within the week",
          (fu.next_due(cfg, now + 2 * 86400) or {}).get("slug") == "2026-11-30-med")
    fu.note_path(cfg, "2026-11-30-med").parent.mkdir(parents=True, exist_ok=True)
    fu.note_path(cfg, "2026-11-30-med").write_text("# Doubling (the med result)\n")
    check("note written: done; an old medium is not taken", fu.next_due(cfg, now + 2 * 86400) is None)
    idx = fu.write_index(cfg).read_text()
    check("the index lists the note", "`2026-11-30-med.md`: Doubling (the med result)" in idx)

    print("2. The scheduler")
    jobs = lambda t: [j[0] for j in due_jobs(cfg, {"inbox": "x"}, t)]
    t20 = now + 3 * 86400 + 25 * 60
    post(tmp, "2026-12-04-top2", "top", "2026-12-04")
    check("a due follow-up is a job past :20", "followup" in jobs(t20))
    check("not before :20", "followup" not in jobs(now + 3 * 86400 + 5 * 60))
    cfg.followup_per_day = 0
    check("off: no job", "followup" not in jobs(t20))
    cfg.followup_per_day = 1

    print("3. The campaigns take the picks; the follow-ups go to the deep queue")
    cdir = tmp / "state" / "campaigns"
    cdir.mkdir(parents=True, exist_ok=True)
    for name in ("goal_pick", "goal_top", "goal_med", "goal_proved"):
        store.add_node(name=name, kind="theorem", topic="graphs", statement=f"theorem {name} : True",
                       informal="x", status="proved" if name == "goal_proved" else "stated")
    (cdir / "picks-2026-12-01.json").write_text(json.dumps([{"rank": 1, "name": "goal_pick"}]))
    (cdir / "followups-2026-11-30-med.json").write_text(json.dumps([{"rank": 1, "name": "goal_med"}]))
    (cdir / "followups-2026-11-20-top.json").write_text(json.dumps(
        [{"rank": 2, "name": "goal_proved"}, {"rank": 1, "name": "goal_top", "title": "T"}]))
    names = [r["name"] for r in cp.adoptable(store, cfg)]
    check("only the pick can start a campaign", names == ["goal_pick"], str(names))
    cfg.campaign_autostart, cfg.campaign_slots = True, 2
    started = cp.adopt(store, cfg, now)
    check("adopt starts the pick alone", started == ["goal_pick"], str(started))
    from aftd.kb.inbox import Inbox, deep_fill
    cfg.cc_agents, cfg.codex_deep_open = ["claude", "codex"], 3
    added = deep_fill(store, cfg, now)
    deep = {it.ref: it for it in Inbox(store).items() if it.kind == "deep"}
    check("the follow-ups wait as deep items, the top one's first, not the proved one",
          [a for a in added if a != "goal_pick"] == ["goal_top", "goal_med"], str(added))
    check("not as campaigns: their why names the result",
          not deep["goal_top"].meta.get("campaign") and "follow-up of AFTD's top result" in deep["goal_top"].why,
          deep["goal_top"].why)
    check("queued once", deep_fill(store, cfg, now) == [])

    print("4. The tool library")
    good = tmp / "count_ones.py"
    good.write_text('"""Count the ones in a bit tuple.\n\ncount_ones((1,0,1)) == 2\n"""\n\n'
                    'def count_ones(t):\n    return sum(t)\n\n\n'
                    'def _selftest():\n    assert count_ones((1, 0, 1)) == 2\n')
    check("a good module passes the check", tl.check(good.read_text()) == "")
    check("no docstring refused", "docstring" in tl.check("def _selftest():\n    pass\n"))
    check("no _selftest refused", "_selftest" in tl.check('"""x"""\ndef f():\n    pass\n'))
    check("a __main__ block refused", "__main__" in tl.check(
        '"""x"""\ndef _selftest():\n    pass\nif __name__ == "__main__":\n    pass\n'))
    tl.tools_dir(cfg).mkdir(parents=True, exist_ok=True)
    tl.path(cfg, "count_ones").write_text(good.read_text())
    pre = tl.prelude(cfg, ["count_ones"], about="x", agent="codex")
    check("prelude carries the code", "def count_ones" in pre and pre.endswith("# --- the script ---\n"))
    try:
        tl.prelude(cfg, ["nope"])
        check("an unknown tool raises", False)
    except ValueError:
        check("an unknown tool raises", True)
    check("the use is counted", tl.usage(cfg)["count_ones"]["uses"] == 1)
    check("listed with its purpose", "Count the ones in a bit tuple." in tl.listing(cfg))
    return 1 if FAILS else 0


if __name__ == "__main__":
    rc = main()
    print("ALL PASSED" if rc == 0 else f"{FAILS} FAILED")
    sys.exit(rc)
