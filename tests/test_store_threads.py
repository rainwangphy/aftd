"""Threads that share a Store each get their own sqlite connection."""

import threading
import sqlite3
from types import SimpleNamespace

from aftd.kb import Store


def test_add_edge_waits_out_busy_writer(tmp_path, monkeypatch):
    store = Store(tmp_path / "kb.sqlite3")
    src, dst = (store.add_node(name=n, kind="theorem", topic="t",
                              statement=f"theorem {n} : True") for n in ("src", "dst"))
    writer = sqlite3.connect(store.path)
    try:
        store.conn.execute("PRAGMA busy_timeout=0")
        writer.execute("BEGIN IMMEDIATE")
        monkeypatch.setattr("aftd.kb.store.time.sleep", lambda _: writer.rollback())
        store.add_edge(src.id, dst.id)
        assert [n.id for n in store.direct_deps(dst.id)] == [src.id]
    finally:
        writer.close()
        store.close()


def test_threads_write_and_read_one_store(tmp_path):
    # 2026-11-03: the recall prefetch and usage rows from worker threads shared
    # the Prover's connection; a lane's loop ended on a None row.
    store = Store(tmp_path / "kb.sqlite3")
    node = store.add_node(name="t_goal", kind="theorem", topic="t",
                          statement="theorem t_goal : True", status="stated")
    usage = SimpleNamespace(input_tokens=1, output_tokens=1)
    errors = []

    def work():
        try:
            for _ in range(200):
                store.record_usage("a", "m", usage)
                store.log("a", "e", node.id)
                assert store.get(node.id) is not None
        except Exception as e:  # noqa: BLE001
            errors.append(e)

    threads = [threading.Thread(target=work) for _ in range(6)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()
    assert not errors, errors
    assert store.conn.execute("SELECT COUNT(*) FROM usage").fetchone()[0] == 1200
    others = set()
    t = threading.Thread(target=lambda: others.add(id(store.conn)))
    t.start(); t.join()
    assert id(store.conn) not in others
    store.close()
