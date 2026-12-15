"""Unbounded node scans preserve creation order without a disk sort."""

from aftd.kb.store import Store


def test_proved_scan_avoids_sorting_proof_rows_in_sqlite(tmp_path):
    store = Store(tmp_path / "kb.sqlite3")
    try:
        for name, stamp, status in [
            ("late", 3, "proved"), ("pending", 1, "stated"),
            ("early", 2, "proved"), ("tie", 2, "proved"),
        ]:
            node = store.add_node(name=name, kind="theorem", topic="t",
                                  statement=f"theorem {name} : True", status=status)
            with store.tx() as c:
                c.execute("UPDATE nodes SET created_at=? WHERE id=?", (stamp, node.id))

        queries = []
        store.conn.set_trace_callback(queries.append)
        proved = store.nodes(status="proved")
        store.conn.set_trace_callback(None)
        assert [n.name for n in proved] == ["early", "tie", "late"]
        assert queries
        for query in queries:
            plan = store.conn.execute("EXPLAIN QUERY PLAN " + query)
            assert not any("TEMP B-TREE" in row["detail"] for row in plan)
        assert store.nodes(status="proved", limit=2) == proved[:2]
        assert store.nodes(status="proved", limit=0) == proved
        assert store.nodes(status="proved", limit=-1) == proved
    finally:
        store.close()
