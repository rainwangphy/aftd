"""A publish's outcome is recorded wherever it was run from: the day's release
(Daily.publish_site) or publish.py by hand -- in logs/daily.log, which the
status page and the publish check read, and in Claude Code's inbox."""

from __future__ import annotations

import os
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from aftd.checks import check_publish  # noqa: E402
from aftd.config import Config  # noqa: E402
from aftd.daily import PUBLISH_RECORDED_ENV, Daily, publish_outcome, record_hand_publish  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb.inbox import Inbox, session_due, takes  # noqa: E402
from aftd.status import _runs  # noqa: E402

FAILED_RELEASE = """=== 2026-10-28 20:00:00 step publish
driver: publishing
daily: publish failed
publish: not committed -- the public CI would fail on this:
  tests/test_web.py failed: FAIL  nothing public still calls it Results; 1 FAILED
driver: step publish exited 1 at 2026-10-28 20:04:29
driver: step publish exited 0
"""
OUT = ("publish: not committed -- the public CI would fail on this:\n"
       "  tests/test_web.py failed: FAIL  nothing public still calls it Results; 1 FAILED")


def setup(tmp: Path) -> Config:
    cfg = Config()
    cfg.root, cfg.db_path, cfg.log_dir = tmp, tmp / "kb.sqlite3", tmp / "logs"
    cfg.log_dir.mkdir()
    cfg.claude_code = True
    return cfg


def at(stamp: str) -> float:
    return time.mktime(time.strptime(stamp, "%Y-%m-%d %H:%M:%S"))


def test_a_failed_release_is_an_urgent_item_for_claude_code() -> None:
    with tempfile.TemporaryDirectory() as t:
        cfg = setup(Path(t))
        store = Store(cfg.db_path)
        publish_outcome(cfg, store, "2026-10-28", False, OUT)
        publish_outcome(cfg, store, "2026-10-28", False, OUT)  # the explanations' publish
        inbox = Inbox(store)
        items = inbox.items()
        assert [(i.kind, i.ref, i.urgent) for i in items] == [("publish", "publish-2026-10-28", 1)]
        assert "tests/test_web.py failed" in items[0].why
        assert takes("claude", items[0]) and not takes("codex", items[0])
        # Urgent: a session is due at any hour, also after 20:00.
        assert session_due(inbox, cfg, now=at("2026-10-28 21:30:00"), agent="claude")
        publish_outcome(cfg, store, "2026-10-29", True, "")
        assert inbox.items() == [] and inbox.get(items[0].id).status == "done"


def test_a_publish_by_hand_is_marked_at_its_time() -> None:
    with tempfile.TemporaryDirectory() as t:
        cfg = setup(Path(t))
        (cfg.log_dir / "daily.log").write_text(FAILED_RELEASE)
        store = Store(cfg.db_path)
        publish_outcome(cfg, store, "2026-10-28", False, OUT)
        start = at("2026-10-28 19:59:00")
        assert [r["state"] for r in _runs(cfg, start, start + 3 * 3600)] == ["failed"]
        assert check_publish(cfg, store, start + 3600)

        states = lambda: [(r["state"], bool(r.get("point")))  # noqa: E731
                          for r in _runs(cfg, start, start + 3 * 3600)]
        # By hand and failing again: no mark (only the day's first publish
        # that goes through is one), and the item stays.
        record_hand_publish(cfg, False, OUT, now=at("2026-10-28 21:20:00"))
        assert states() == [("failed", False)], states()
        assert check_publish(cfg, store, start + 3600)
        assert [i.kind for i in Inbox(store).items()] == ["publish"]

        record_hand_publish(cfg, True, "", now=at("2026-10-28 21:31:00"))
        log = (cfg.log_dir / "daily.log").read_text()
        assert log.endswith("=== 2026-10-28 21:31:00 publish by hand (scripts/publish.py --push)\n"
                            "daily: publish ok\n"), log[-200:]
        # The release stays failed at 20:00; the site went out at 21:31, marked there.
        assert states() == [("failed", False), ("done", True)], states()
        assert _runs(cfg, start, start + 3 * 3600)[-1]["start"] == at("2026-10-28 21:31:00")
        assert check_publish(cfg, store, start + 3600) == []
        assert Inbox(store).items() == []


def test_the_release_leaves_the_record_to_itself() -> None:
    """Daily runs publish.py with the variable set, so the outcome is
    written once, by the release."""
    with tempfile.TemporaryDirectory() as t:
        cfg = setup(Path(t))
        seen = {}

        def run(cmd, **kw):
            seen["env"] = kw.get("env") or {}
            return subprocess.CompletedProcess(cmd, 1, OUT, "")

        d = Daily(cfg, log=lambda m: seen.setdefault("log", []).append(m), day="2026-10-28")
        d.store = Store(cfg.db_path)
        real, subprocess.run = subprocess.run, run
        try:
            d.publish_site()
        finally:
            subprocess.run = real
        assert seen["env"].get(PUBLISH_RECORDED_ENV) == "1"
        assert any(m.startswith("daily: publish failed") for m in seen["log"])
        assert d.report.published == "failed"
        assert [i.ref for i in Inbox(d.store).items()] == ["publish-2026-10-28"]
        # publish.py sees the variable and records nothing of its own.
        src = (Path(__file__).resolve().parents[1] / "scripts" / "publish.py").read_text()
        assert "not os.environ.get(PUBLISH_RECORDED_ENV)" in src


if __name__ == "__main__":
    test_a_failed_release_is_an_urgent_item_for_claude_code()
    test_a_publish_by_hand_is_marked_at_its_time()
    test_the_release_leaves_the_record_to_itself()
    print("ALL PASSED")
