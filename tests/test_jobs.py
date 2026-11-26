"""Long computations: queued, started by the scheduler, recorded as experiments (aftd/kb/jobs.py)."""

from __future__ import annotations

import sys
import tempfile
import time
from argparse import Namespace
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.kb import jobs as jb  # noqa: E402
from aftd.cli import cmd_jobs  # noqa: E402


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


@pytest.mark.parametrize("marker", ["CODEX_THREAD_ID", "CODEX_SESSION_ID"])
def test_scheduler_does_not_reap_or_launch_inside_codex(tmp_path, monkeypatch, capsys, marker):
    cfg = Config()
    cfg.db_path, cfg.log_dir, cfg.root = tmp_path / "kb.sqlite3", tmp_path, tmp_path
    cfg.long_compute_parallel = 1
    store = Store(cfg.db_path)
    jobs = jb.Jobs(store)
    running = jobs.queue(code="print(1)", question="running", hours=1, threads=1)
    jobs.set(running, status="running", pid=999999)
    queued = jobs.queue(code="print(2)", question="queued", hours=1, threads=1)
    monkeypatch.delenv("CODEX_THREAD_ID", raising=False)
    monkeypatch.delenv("CODEX_SESSION_ID", raising=False)
    monkeypatch.setenv(marker, "test-session")

    assert cmd_jobs(Namespace(action="run"), cfg) == 0
    assert jobs.get(running.id).status == "running"
    assert jobs.get(queued.id).status == "queued"
    assert "external scheduler" in capsys.readouterr().out


def test_unavailable_process_check_does_not_mark_job_dead(monkeypatch):
    def unavailable(*args, **kwargs):
        raise OSError("ps unavailable")

    monkeypatch.setattr(jb.subprocess, "run", unavailable)
    assert jb._alive(12345)


def test_experiment_record_keeps_end_of_long_output(tmp_path, monkeypatch):
    from aftd import sandbox

    cfg = Config()
    cfg.db_path, cfg.log_dir, cfg.root = tmp_path / "kb.sqlite3", tmp_path, tmp_path
    store = Store(cfg.db_path)
    job = jb.Jobs(store).queue(code="print(1)", question="long search", hours=1, threads=1)
    monkeypatch.setattr(sandbox, "engine", lambda *args: sandbox.Engine("python", sys.executable, 1))
    monkeypatch.setattr(sandbox, "run_python", lambda *args, **kwargs: sandbox.RunResult(
        True, "start\n" + "x" * 20000 + "\nfinal counterexample", "", 0, 1))

    done = jb.execute(cfg, store, job.ref)
    row = store.conn.execute("SELECT json_extract(meta,'$.output') FROM attempts WHERE id=?",
                             (done.experiment,)).fetchone()
    assert "start" in row[0] and "final counterexample" in row[0]
    assert "final counterexample" in done.meta["tail"]


if __name__ == "__main__":
    test_queue_run_and_record()
    print("all passed")
