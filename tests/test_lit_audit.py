"""The literature audit counted from the records (aftd/kb/lit_audit.py)."""

from __future__ import annotations

import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.kb import OpenProblems, Store, lit_audit  # noqa: E402


def test_counts_and_errata():
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    OpenProblems(store)  # its tables: scouted_papers, open_problems
    c = store.conn
    for aid, verdict in (("2610.00001", "read"), ("2610.00002", "screened_out")):
        c.execute("INSERT INTO scouted_papers (arxiv_id, title, verdict, scanned_at) "
                  "VALUES (?,?,?,?)", (aid, "t", verdict, time.time()))
    c.commit()
    store.add_node(name="paper_thm", kind="theorem", topic="t", statement="theorem paper_thm : True",
                   status="proved", meta={"provenance": "literature", "source": "arXiv:2610.00001, Thm 1"})
    store.add_node(name="imported", kind="theorem", topic="t", statement="theorem imported : True",
                   status="proved", meta={"provenance": "literature", "lean_from": {"repo": "x"}})
    store.add_node(name="thm_false", kind="theorem", topic="t", statement="theorem thm_false : True",
                   status="proved", meta={"provenance": "erratum", "source": "arXiv:2610.00001v2, Thm 2"})
    k = lit_audit.counts(store)
    assert k["papers_scanned"] == 2 and k["papers_read"] == 1
    assert k["literature_statements"] == {"proved": 1}, k  # the import is not counted
    assert [e[1] for e in k["errata"]] == ["thm_false"] and k["errata_papers"] == 1
    md = lit_audit.report(store)
    assert "Errata" in md and "thm_false" in md


if __name__ == "__main__":
    test_counts_and_errata()
    print("all passed")
