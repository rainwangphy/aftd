"""The local index of what papers ask (aftd/asked_index.py)."""
from __future__ import annotations

import json
import sqlite3

from aftd import asked_index as ai


def test_asked_index_finds_the_passage_that_asks(tmp_path):
    src = tmp_path / "src"
    src.mkdir()
    rows = [
        {"id": "2404.00001", "t": "Kernels", "c": "math.CO", "a": "We study quasi-kernels in digraphs.",
         "p": ["We ask whether every source-free digraph has a small quasi-kernel."]},
        {"id": "2611.00002", "t": "Later", "c": "math.CO", "a": "Small quasi-kernels in source-free digraphs.", "p": []},
        {"id": "2101.00003", "t": "Codes", "c": "cs.IT", "a": None, "p": ["The capacity remains open."]},
    ]
    (src / "x.jsonl").write_text("\n".join(json.dumps(r) for r in rows))
    db = tmp_path / "i.db"
    assert ai.build(src, db) == 5
    con = sqlite3.connect(db)
    got = ai.find(con, "Does every source-free digraph have a small quasi-kernel $K$?", before="2610")
    assert [g["paper"] for g in got] == ["2404.00001"] and got[0]["kind"] == "asks"
    assert ai.find(con, "Is it one of the two?") == []
    papers = tmp_path / "scout"
    papers.mkdir()
    (papers / "2612-00009-tilings.md").write_text("Tilings. " * 60 + "We ask whether every hexagon tiling is rigid.")
    (papers / "2101-00003-old.md").write_text("It remains open.")
    assert ai.add(db, papers, {"2612.00009": "Tilings"}) == 1 and ai.add(db, papers, {}) == 0
    assert ai.find(con, "rigid hexagon tiling")[0]["paper"] == "2612.00009"
