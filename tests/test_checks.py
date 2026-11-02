"""The consistency checks (aftd/checks.py): each finds what is missing and says
nothing when all is there; a check that breaks is a finding, not an error. No
Lean, no model, no network.

Run with `python3 tests/test_checks.py`.
"""

from __future__ import annotations

import datetime as dt
import fcntl
import json
import os
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd import checks  # noqa: E402
from aftd.agents import blog  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.daemon import Daemon  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb.inbox import Inbox  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    FAILS += not cond


# 15:00 on 28 October: after the round trip became the default, before the release.
NOW = dt.datetime(2026, 10, 28, 15, 0).timestamp()
DAY = "2026-10-28"


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-checks-"))
    cfg = Config()
    cfg.root = tmp
    cfg.db_path = tmp / "state" / "kb.sqlite3"
    cfg.log_dir = tmp / "logs"
    cfg.log_dir.mkdir(parents=True)
    cfg.daemon_publish = "20:00"
    cfg.scheduler_lane, cfg.deepseek_lane, cfg.formalize_lane = False, False, False
    cfg.proposing_lane = False
    cfg.status_minutes = 0
    store = Store(cfg.db_path)

    def run(name: str) -> list[str]:
        return checks.CHECKS[name](cfg, store, NOW)

    def at(t: float) -> None:  # the newest event happened at t
        store.conn.execute("UPDATE events SET ts=? WHERE id=(SELECT MAX(id) FROM events)", (t,))
        store.conn.commit()

    print("1. every check runs on an empty knowledge base")
    found = checks.run(cfg, store, NOW)
    check("none of them breaks", not [f for f in found if "check failed" in f.text],
          str([f.text for f in found]))

    print("2. lanes")
    check("a lane not running, with no log, is reported",
          run("lanes") == ["lane gemini is not running"], str(run("lanes")))
    gem = Daemon(cfg, log=lambda m: None, lane="gemini")
    gem.lock_path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(gem.lock_path, os.O_RDWR | os.O_CREAT, 0o644)
    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)  # the lane "runs"
    log = cfg.log_dir / f"daemon-{DAY}.log"
    log.write_text("11:00:00   prover -> some_lemma  (attempt 1, topic graphs, depth 0)\n")
    got = run("lanes")
    check("a lane at work, silent for four hours, is reported",
          len(got) == 1 and "written nothing for 4.0 h" in got[0], str(got))
    log.write_text("11:00:00 daemon: DeepSeek peak hours; idle until 2026-10-28 18:00\n")
    check("a lane waiting may be silent", run("lanes") == [], str(run("lanes")))
    log.write_text("14:50:00   prover -> some_lemma  (attempt 1, topic graphs, depth 0)\n")
    check("a lane at work that wrote lately is fine", run("lanes") == [], str(run("lanes")))

    print("3. proving")
    gem.info_path.write_text(json.dumps({"started": NOW - 86400}))
    check("nothing proved while the lane runs is reported",
          run("proving") == ["nothing proved for ever while the proving lane runs"],
          str(run("proving")))
    n = store.add_node(name="a_lemma", kind="lemma", topic="graphs",
                       statement="theorem a_lemma : True", status="stated")
    store.log("kb", "node_proved", n.id, name=n.name)
    at(NOW - 3600)
    check("a proof an hour ago is fine", run("proving") == [], str(run("proving")))
    gem.info_path.write_text(json.dumps({"started": NOW - 600}))
    store.log("kb", "node_proved", n.id, name=n.name)
    at(NOW - 10 * 3600)
    check("a lane just started is not judged yet", run("proving") == [], str(run("proving")))
    fcntl.flock(fd, fcntl.LOCK_UN)
    os.close(fd)

    print("4. research posts and blog drafts")
    r = store.add_node(name="big_result", kind="theorem", topic="graphs",
                       statement="theorem big_result : True", proof=":= trivial",
                       status="proved", meta={"advance": "settles a question"})
    store.conn.execute("UPDATE nodes SET axioms='propext' WHERE id=?", (r.id,))
    store.log("kb", "node_proved", r.id, name=r.name)
    at(NOW - 3 * 3600)
    got = run("research posts")
    check("a research-level result with no draft after three hours is reported",
          len(got) == 1 and got[0].startswith("big_result (big_result)"), str(got))
    store.update(r.id, meta={**store.by_name("big_result").meta, "blog": "x"})
    check("one with a draft is fine", run("research posts") == [], str(run("research posts")))

    post = blog.Post(slug="2026-10-26-op-1", date="2026-10-26", key="OP-1",
                     theorems=["big_result"])
    path = blog.save_draft(cfg, post)
    os.utime(path, (NOW - 2 * 86400, NOW - 2 * 86400))
    got = run("blog drafts")
    check("a draft two days old, not in the inbox, is reported",
          len(got) == 1 and "2026-10-26-op-1 has waited" in got[0], str(got))
    Inbox(store).add("review_post", post.slug, why="to review")
    check("one waiting in the inbox is fine", run("blog drafts") == [], str(run("blog drafts")))
    post.status = "approved"
    blog.save_draft(cfg, post)
    got = run("blog drafts")
    check("an approved post missing from the site is reported",
          len(got) == 1 and "approved but not in" in got[0], str(got))
    (tmp / blog.BLOG_DIR).mkdir(parents=True)
    (tmp / blog.BLOG_DIR / f"{post.slug}.json").write_text("{}")
    check("one on the site is fine", run("blog drafts") == [], str(run("blog drafts")))

    print("5. round trip")
    c = store.add_node(name="new_claim", kind="theorem", topic="graphs", origin="operator:claude",
                       statement="theorem new_claim : True", status="stated",
                       meta={"provenance": "original"})
    store.conn.execute("UPDATE nodes SET created_at=? WHERE id=?", (NOW - 3600, c.id))
    store.conn.commit()
    got = run("round trip")
    check("a claim added without the round trip is reported",
          len(got) == 1 and "new_claim" in got[0], str(got))
    store.update(c.id, meta={**c.meta, "roundtrip": {"ok": True}})
    check("one round-tripped is fine", run("round trip") == [], str(run("round trip")))
    i = store.add_node(name="imported_claim", kind="theorem", topic="graphs",
                       origin="operator:claude", statement="theorem imported_claim : True",
                       status="stated", meta={"provenance": "literature", "lean_from": {"repo": "x"}})
    store.conn.execute("UPDATE nodes SET created_at=? WHERE id=?", (NOW - 3600, i.id))
    store.conn.commit()
    check("someone else's Lean is not round-tripped", run("round trip") == [],
          str(run("round trip")))

    print("6. proposing")
    cfg.proposing_lane = True
    (cfg.db_path.parent / "proposing.json").write_text(
        json.dumps({"day": DAY, "starts": [NOW - 3 * 3600]}))
    check("a session that pitched nothing is reported",
          run("proposing") == ["1 proposing session(s) ran today and pitched nothing"],
          str(run("proposing")))
    store.log(cfg.propose_agent, "pitch", None, candidate=None)
    at(NOW - 2.5 * 3600)
    check("one that pitched is fine", run("proposing") == [], str(run("proposing")))

    print("7. status page, News, backups")
    cfg.scheduler_lane, cfg.status_minutes = True, 10
    status = tmp / "state" / "status-branch" / "status.json"
    status.parent.mkdir(parents=True)
    status.write_text(json.dumps({"generated": NOW - 3600}))
    got = run("status page")
    check("a status file an hour old is reported", len(got) == 1 and "1.0 h ago" in got[0], str(got))
    status.write_text(json.dumps({"generated": NOW - 60}))
    check("a fresh one is fine", run("status page") == [], str(run("status page")))

    news = tmp / "platform" / "web" / "news.json"
    news.parent.mkdir(parents=True, exist_ok=True)
    news.write_text(json.dumps({"entries": [{"date": "2026-10-26"}]}))
    got = run("news")
    check("a missed release is reported", len(got) == 1 and "2026-10-27" in got[0], str(got))
    news.write_text(json.dumps({"entries": [{"date": "2026-10-26"}, {"date": "2026-10-27"}]}))
    check("yesterday's entry is enough", run("news") == [], str(run("news")))

    dlog = cfg.log_dir / "daily.log"
    check("no publish log, nothing to say", run("publish") == [], str(run("publish")))
    dlog.write_text("daily: publish ok\n=== step publish\ndaily: publish failed\n"
                    "publish: not committed -- the public CI would fail on this:\n")
    got = run("publish")
    check("a failed publish is reported", len(got) == 1 and "failed" in got[0], str(got))
    dlog.write_text(dlog.read_text() + "daily: publish ok\ndaily: explained 3 theorem(s)\n")
    check("a later publish that went through clears it", run("publish") == [], str(run("publish")))

    b = cfg.log_dir / "backup.log"
    b.write_text("2026-10-28 12:15:10 kb backed up: kb-20261028-1215.sqlite3.gz\n")
    check("a backup three hours old is fine", run("backups") == [], str(run("backups")))
    b.write_text("2026-10-28 00:15:10 kb backed up: kb.sqlite3.gz\n")
    check("one fifteen hours old is reported", len(run("backups")) == 1, str(run("backups")))
    b.write_text("2026-10-28 12:15:10 ERROR: kb backup failed or did not pass integrity_check\n")
    check("a failed one is reported", "failed" in " ".join(run("backups")), str(run("backups")))

    import time
    print("7b. disks, frontier sessions, returns")
    check("a disk with room is fine", checks.check_disks(cfg, store, NOW) == []
          or all("GiB free" in f for f in checks.check_disks(cfg, store, NOW)))
    lt = lambda dt: time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(NOW - dt))
    day = time.strftime("%Y-%m-%d", time.localtime(NOW))
    lines = []
    for k in range(4):
        lines += [f"=== {lt(3600 * (k + 1))} Codex session 2 (terra): 1 item(s) waiting",
                  f"=== {lt(3600 * (k + 1) - 10)} Codex session 2 exited 1"]
    lines += [f"=== {lt(600)} Claude Code session 1: 3 item(s) waiting",
              f"=== {lt(500)} Claude Code session 1 exited 0"]
    (cfg.log_dir / f"inbox-cc-{day}.log").write_text("\n".join(lines) + "\n")
    found = checks.check_frontier_sessions(cfg, store, NOW)
    check("sessions that failed at once are counted, per agent",
          len(found) == 1 and found[0].startswith("4 Codex sessions"), str(found))
    for _ in range(3):
        store.log("inbox", "reopened", None, item=77, kind="prove", ref="x", note="")
    found = checks.check_returns(cfg, store, time.time())
    check("an item put back three times is reported", any("IN-77" in f for f in found), str(found))

    print("8. reports")
    real = dict(checks.CHECKS)
    checks.CHECKS["broken"] = lambda *a: 1 / 0
    try:
        found = checks.run(cfg, store, NOW)
    finally:
        checks.CHECKS.clear()
        checks.CHECKS.update(real)
    check("a check that breaks is a finding",
          any(f.check == "broken" and "ZeroDivisionError" in f.text for f in found))
    out, found = checks.write(cfg, store, DAY, NOW)
    text = out.read_text()
    check("written to logs/checks-<day>.md, with a heading that counts",
          out.name == f"checks-{DAY}.md"
          and f"Consistency checks: {len(found)} problem(s)" in text, text[:300])
    check("all pass, said so", "all pass" in checks.report([])[0])

    print(f"\n{'all passed' if not FAILS else f'{FAILS} FAILED'}")
    return 1 if FAILS else 0


def test_main():
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
