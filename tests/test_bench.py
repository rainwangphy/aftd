"""The prover benchmark's pieces that need no Lean: renaming the target,
the helpers' commands, the time-travel view, freezing from a database.

Run with `python3 tests/test_bench.py`.
"""

from __future__ import annotations

import json
import sqlite3
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.bench import TimeView, freeze, helper_blocks, helper_commands, rename_target, summarize
from aftd.kb import Node

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + ("" if cond else f"   {detail}"))
    if not cond:
        FAILS += 1


def test_rename() -> None:
    s = "set_option autoImplicit true in\ntheorem Foo.bar (n : ℕ) : Foo.bar' n = 0"
    got = rename_target(s, "Foo.bar", "Foo.bar_bench")
    check("rename: header only", got == s.replace("theorem Foo.bar ", "theorem Foo.bar_bench "), got)
    check("rename: a longer name is not the target",
          rename_target("theorem foo_two : True", "foo", "foo_bench") is None)
    check("rename: lemma keyword", rename_target("lemma x : True", "x", "x_b") == "lemma x_b : True")


def test_helpers() -> None:
    h = ("open SimpleGraph\nuniverse u\nset_option maxHeartbeats 400000 in\n"
         "def cex : ℕ := 3\n\nlemma helper_lem : cex = 3 := rfl\n\ndef other : ℕ := 1")
    check("commands: open + universe, not `... in`",
          helper_commands(h) == "open SimpleGraph\nuniverse u", helper_commands(h))
    blocks = helper_blocks(h, {"cex"})
    check("blocks: the statement's definitions only",
          "def cex" in blocks and "helper_lem" not in blocks and "other" not in blocks, blocks)


class _Store:
    def __init__(self, nodes):
        self.n = {x.id: x for x in nodes}

    def search(self, q, limit=25, include_failed=False):
        return list(self.n.values())[:limit]

    def by_name(self, name):
        return next((x for x in self.n.values() if x.name == name), None)

    def get(self, i):
        return self.n.get(i)

    def direct_deps(self, i):
        return list(self.n.values())

    def dependents(self, i):
        return []

    def nodes(self, *a, limit=None, **kw):
        return list(self.n.values())


def test_view() -> None:
    mk = lambda i, st="proved": Node(id=i, name=i, kind="theorem", topic="t",  # noqa: E731
                                     statement="theorem x : True", status=st)
    s = _Store([mk("old"), mk("new"), mk("target"), mk("def_used"), mk("stated", "stated")])
    at = {"old": 10.0, "new": 30.0, "target": 25.0, "def_used": 40.0}
    v = TimeView(s, at, cutoff=20.0, allowed={"def_used"})
    names = sorted(n.name for n in v.search("x"))
    check("view: proved before the cutoff, and what the statement uses",
          names == ["def_used", "old"], str(names))
    check("view: the target is hidden", v.by_name("target") is None)
    check("view: a node with no proof time counts as old",
          TimeView(_Store([mk("legacy")]), {}, 20.0, set()).visible(mk("legacy")))


def test_freeze() -> None:
    with tempfile.TemporaryDirectory() as d:
        db = Path(d) / "kb.sqlite3"
        c = sqlite3.connect(db)
        c.executescript("""
          CREATE TABLE nodes (id TEXT, name TEXT, kind TEXT, topic TEXT, informal TEXT,
            statement TEXT, meta TEXT, status TEXT);
          CREATE TABLE attempts (id INTEGER PRIMARY KEY, ts REAL, node_id TEXT, agent TEXT,
            model TEXT, kind TEXT, outcome TEXT, turns INTEGER);
        """)
        nodes = [("e", "easy_one", "{}"), ("h", "hard_one", json.dumps({"helpers": "open Nat\ndef q := 1"})),
                 ("o", "op_one", "{}")]
        for i, name, meta in nodes:
            c.execute("INSERT INTO nodes VALUES (?,?,?,?,?,?,?,?)",
                      (i, name, "theorem", "t", "", f"theorem {name} : True", meta, "proved"))
        rows = [(1.0, "e", "prover", "prove", "proved"),
                (2.0, "h", "prover", "prove", "failed"), (3.0, "h", "operator:codex", "prove", "proved"),
                (4.0, "o", "operator:claude", "prove", "proved")]
        for ts, nid, agent, kind, out in rows:
            c.execute("INSERT INTO attempts (ts,node_id,agent,model,kind,outcome,turns) VALUES (?,?,?,?,?,?,?)",
                      (ts, nid, agent, "", kind, out, 3))
        c.commit()
        s = freeze(db, Path(d) / "s.json")
        by = {it["name"]: it for it in s["items"]}
        check("freeze: one per stratum",
              {k: v["stratum"] for k, v in by.items()} == {"easy_one": "easy", "hard_one": "hard", "op_one": "op"},
              str({k: v["stratum"] for k, v in by.items()}))
        check("freeze: cutoff is the first attempt", by["hard_one"]["cutoff_ts"] == 2.0)
        check("freeze: helpers keep their commands", by["hard_one"]["commands"] == "open Nat")
        check("freeze: renamed", by["hard_one"]["statement"] == "theorem hard_one_bench : True")


def test_summary() -> None:
    rows = [{"stratum": "easy", "outcome": "proved", "cost_usd": 0.1, "turns": 4},
            {"stratum": "hard", "outcome": "unsolved", "cost_usd": 0.2, "turns": 60},
            {"stratum": "hard", "outcome": "invalid"}]
    s = summarize(rows)
    check("summary: invalid items are not scored", s["all"]["n"] == 2 and s["invalid"] == 1, str(s))


if __name__ == "__main__":
    for t in (test_rename, test_helpers, test_view, test_freeze, test_summary):
        print(t.__name__)
        t()
    print("FAILED" if FAILS else "all passed")
    sys.exit(1 if FAILS else 0)
