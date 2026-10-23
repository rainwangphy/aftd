"""The REPL replay log must only ever grow at the tail.

`ReplSession.sync` replays a proved-node log into a live Lean session and keeps
what it has already applied. If a later call reorders the prefix, the session is
thrown away and `import Mathlib` runs again -- about two minutes. Proving a node
that was proposed early used to do exactly that, because the log was ordered by
creation time. Run with `python3 tests/test_replay_order.py`; needs no Lean and
no API key.
"""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import Store
from aftd.lean.repl import ReplResponse, ReplSession


def _mk(store: Store, name: str) -> str:
    n = store.add_node(
        name=name,
        kind="theorem",
        topic="algorithms",
        statement=f"theorem {name} : True",
        status="stated",
    )
    # add_node stamps created_at from the clock; space them out so creation
    # order is unambiguous and differs from the order we prove them in.
    time.sleep(0.01)
    return n.id


def _log(store: Store) -> list[str]:
    return [n.name for n in store.proved_in_order()]


def _is_prefix(a: list[str], b: list[str]) -> bool:
    return b[: len(a)] == a


def main() -> int:
    with tempfile.TemporaryDirectory() as d:
        store = Store(Path(d) / "kb.sqlite3")
        # Created early, proved last -- the case that used to reshuffle the log.
        early = _mk(store, "created_first_proved_last")
        mid = _mk(store, "created_second")
        late = _mk(store, "created_last")

        history: list[list[str]] = []
        for nid in (late, mid, early):
            store.update(nid, status="proved")
            history.append(_log(store))

        for prev, nxt in zip(history, history[1:]):
            assert _is_prefix(prev, nxt), f"log reshuffled: {prev} -> {nxt}"
        assert history[-1] == [
            "created_last",
            "created_second",
            "created_first_proved_last",
        ], history[-1]

        # Dependencies still compile before their dependents even if a
        # dependency is proved after the node that uses it.
        dep = _mk(store, "dependency_proved_second")
        use = _mk(store, "dependent_proved_first")
        store.add_edge(dep, use)
        store.update(use, status="proved")
        store.update(dep, status="proved")
        log = _log(store)
        assert log.index("dependency_proved_second") < log.index(
            "dependent_proved_first"
        ), log

        # A definition that type-checks is inserted with status='proved'
        # directly and never goes through `update` -- it still has to land at
        # the tail, not at the head.
        before = _log(store)
        store.add_node(
            name="definition_inserted_already_proved",
            kind="def",
            topic="algorithms",
            statement="def definition_inserted_already_proved : Prop",
            proof=":= True",
            status="proved",
        )
        after = _log(store)
        assert _is_prefix(before, after), f"log reshuffled: {before} -> {after}"
        assert after[-1] == "definition_inserted_already_proved", after

        # Reopening the database must not renumber anything.
        store.close()
        again = Store(Path(d) / "kb.sqlite3")
        assert _log(again) == after, (_log(again), after)
        again.close()

    # A batch's queued nodes come after the proved ones; a node the agents
    # prove meanwhile lands between them. The session applies it on top
    # instead of restarting (minutes per item of the batch).
    session = ReplSession(Path(d))
    restarts: list[int] = []

    def commit(node_id, source, timeout=600):
        session.applied.append((node_id, source))
        return ReplResponse()

    def restart():
        restarts.append(1)
        session.applied = []

    session.commit, session.restart = commit, restart
    session.sync([("p1", "a"), ("q1", "b")])
    session.sync([("p1", "a"), ("p2", "c"), ("q1", "b"), ("q2", "d")])
    assert not restarts, "a log that only grew in the middle restarted the session"
    assert sorted(session.applied) == [("p1", "a"), ("p2", "c"), ("q1", "b"), ("q2", "d")], session.applied
    session.sync([("p1", "a"), ("p2", "c"), ("q1", "b2")])
    assert restarts, "a node applied with other source must restart the session"

    print("replay order: ok")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
