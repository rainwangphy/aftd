"""Long computations: queued, started by the scheduler, recorded as experiments (aftd/kb/jobs.py)."""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import jobs as jb  # noqa: E402


def test_queue_run_and_record():
    tmp = Path(tempfile.mkdtemp())
    cfg = Config()
    cfg.db_path, cfg.log_dir, cfg.root = tmp / "kb.sqlite3", tmp, tmp
    cfg.long_compute_parallel = 1
    store = Store(cfg.db_path)
    jobs = jb.Jobs(store)
    a = jobs.queue(code="print('found 0 counterexamples up to n = 9')", question="search n <= 9",
                   hours=0.01, threads=1, about="main_goal", agent="operator:codex")
    b = jobs.queue(code="print(2)", question="second", hours=0.01, threads=1, about="other")
    launched = []
    started = jb.run_due(cfg, store, launch=lambda c, j: launched.append(j.ref) or 999999)
    assert started == ["J-1"] and launched == ["J-1"], started
    assert jobs.get(b.id).status == "queued"  # one slot
    # Its process is gone (pid 999999): marked failed, and the next one starts.
    started = jb.run_due(cfg, store, launch=lambda c, j: 999998)
    assert jobs.get(a.id).status == "failed" and started == ["J-2"], started
    # Run one here, in the sandbox, if the compute environment is there.
    import shutil
    py = shutil.which("python3")
    cfg.compute_python = py
    c = jobs.queue(code="print('found 0 counterexamples up to n = 9')", question="again",
                   hours=0.01, threads=1, about="main_goal", agent="operator:codex")
    done = jb.execute(cfg, store, c.ref)
    if done.status == "done":
        row = store.conn.execute("SELECT kind, name, json_extract(meta,'$.job') FROM attempts "
                                 "WHERE id=?", (done.experiment,)).fetchone()
        assert tuple(row) == ("experiment", "main_goal", c.ref), tuple(row)
        assert "found 0" in done.meta["tail"]
    else:  # no sandbox here: the failure is recorded, not lost
        assert done.status == "failed" and done.finished_at > 0
    assert [j.ref for j in jobs.all(about="main_goal")] == ["J-1", "J-3"]


if __name__ == "__main__":
    test_queue_run_and_record()
    print("all passed")
