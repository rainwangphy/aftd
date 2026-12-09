"""A failed REPL restart must preserve the original failed Lean check."""

from types import SimpleNamespace

import pytest

from aftd.lean.env import LeanEnv
from aftd.lean.repl import ReplPool, ReplTimeout


@pytest.mark.parametrize("restart_fails", [False, True])
def test_timeout_remains_a_failed_check_if_restart_also_times_out(restart_fails):
    class Session:
        stopped = False
        restarted = False

        def sync(self, committed, timeout):
            raise ReplTimeout("replay timed out")

        def restart(self):
            self.restarted = True
            if restart_fails:
                raise ReplTimeout("restart timed out")

        def stop(self):
            self.stopped = True

    session = Session()
    released = []
    env = object.__new__(LeanEnv)
    env.ensure_ready = lambda: None
    env.cfg = SimpleNamespace(commit_timeout=1, check_timeout=1)
    env._committed_log = lambda: []
    env.pool = SimpleNamespace(acquire=lambda: session, release=released.append)

    result = env.elaborate("theorem candidate : True := by trivial")

    assert result.timed_out and not result.ok and not result.verified
    assert session.restarted and session.stopped == restart_fails
    assert released == [session]


def test_acquire_timeout_is_a_failed_check():
    env = object.__new__(LeanEnv)
    env.ensure_ready = lambda: None

    def acquire():
        raise ReplTimeout("startup timed out")

    env.pool = SimpleNamespace(acquire=acquire)
    result = env.elaborate("theorem candidate : True := by trivial")
    assert result.timed_out and not result.ok and not result.verified


def test_failed_recycle_keeps_a_stopped_session_in_the_pool(tmp_path):
    session = SimpleNamespace(stopped=False)
    session.stop = lambda: setattr(session, "stopped", True)
    pool = ReplPool(tmp_path, size=1)
    pool._all.append(session)
    pool._free.put(session)

    def recycle(_):
        raise ReplTimeout("startup timed out")

    pool._recycle = recycle
    with pytest.raises(ReplTimeout):
        pool.acquire()
    assert session.stopped and pool._free.get_nowait() is session


def test_failed_spawn_stops_the_partial_session(tmp_path, monkeypatch):
    sessions = []

    class Session:
        def __init__(self, *args, **kwargs):
            self.stopped = False
            sessions.append(self)

        def start(self):
            raise ReplTimeout("startup timed out")

        def stop(self):
            self.stopped = True

    monkeypatch.setattr("aftd.lean.repl.ReplSession", Session)
    pool = ReplPool(tmp_path, size=1)
    with pytest.raises(ReplTimeout):
        pool.acquire()
    assert sessions[0].stopped and not pool._all


def test_replay_timeout_names_the_node():
    """Every session restarts into the same node: the log must say which."""
    from aftd.lean.repl import ReplSession

    logged = []
    session = object.__new__(ReplSession)
    session.applied = []
    session.log = logged.append

    def commit(node_id, source, *, timeout):
        if node_id == "heavy":
            raise ReplTimeout(f"REPL did not answer within {timeout}s")
        session.applied.append((node_id, source))
        return SimpleNamespace(has_error=False)

    session.commit = commit
    with pytest.raises(ReplTimeout):
        session.sync([("light", "a"), ("heavy", "b"), ("after", "c")], timeout=7)
    assert session.applied == [("light", "a")]
    assert any("heavy" in line and "7s" in line for line in logged)
