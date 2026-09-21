"""Funding drawdown and result attribution for the results board.

No Lean, no API key, no real database: a temporary `usage` table and a handful
of stub nodes are enough, because the accounting is the only thing here that
can be wrong in a way a reader would not notice.
"""

from __future__ import annotations

import json
import sqlite3
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))

from board import attribute, charge_usage, load_grants, money  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(
        ("  PASS  " if cond else "  FAIL  ")
        + label
        + (f"   {detail}" if detail and not cond else "")
    )
    if not cond:
        FAILS += 1


def usage_db(dirpath: Path, rows: list[tuple[float, int, int]]) -> Path:
    """rows: (ts, input_tokens, output_tokens) against one fixed model."""
    path = dirpath / "kb.sqlite3"
    con = sqlite3.connect(path)
    con.execute(
        "CREATE TABLE usage (id INTEGER PRIMARY KEY, ts REAL, agent TEXT,"
        " model TEXT, input_tokens INT, output_tokens INT, cache_read INT,"
        " cache_write INT)"
    )
    con.executemany(
        "INSERT INTO usage (ts, agent, model, input_tokens, output_tokens,"
        " cache_read, cache_write) VALUES (?,'prover','claude-opus-5',?,?,0,0)",
        rows,
    )
    con.commit()
    con.close()
    return path


def node(nid: str, ts: float, seq: int):
    return types.SimpleNamespace(id=nid, updated_at=ts, proved_seq=seq)


def grants(*specs) -> list[dict]:
    """specs: (funder, amount, iso_date) -- written through load_grants so the
    parsing and the sorting are under test too."""
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "funding.json"
        p.write_text(
            json.dumps(
                {
                    "currency": "USD",
                    "grants": [
                        {"funder": f, "amount_usd": a, "at": at} for f, a, at in specs
                    ],
                }
            )
        )
        gs, _ = load_grants(p)
    return gs


def main() -> int:
    print("funding")
    # A grant with no funder or no money is not a grant.
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "funding.json"
        p.write_text(
            json.dumps(
                {
                    "grants": [
                        {"funder": "", "amount_usd": 10},
                        {"funder": "Nobody", "amount_usd": 0},
                        {"funder": "Late", "amount_usd": 5, "at": "2026-02-01"},
                        {"funder": "Early", "amount_usd": 5, "at": "2026-01-01"},
                    ]
                }
            )
        )
        gs, cur = load_grants(p)
    check(
        "empty and zero grants are dropped",
        [g["funder"] for g in gs] == ["Early", "Late"],
        str([g["funder"] for g in gs]),
    )
    check("currency defaults to USD", cur == "USD", cur)
    check(
        "missing funding.json is not an error",
        load_grants(Path("/nope/none.json")) == ([], "USD"),
    )
    check(
        "money uses the symbol it knows",
        money(1234.5, "USD") == "$1,234.50",
        money(1234.5, "USD"),
    )
    check(
        "and falls back to the code it does not",
        money(2, "XYZ") == "2.00 XYZ",
        money(2, "XYZ"),
    )

    print("\ndrawdown")
    t0 = 1_800_000_000.0
    hour = 3600.0
    with tempfile.TemporaryDirectory() as d:
        # Four calls: one before any grant, three after.
        db = usage_db(
            Path(d),
            [
                (t0, 10_000, 1_000),
                (t0 + hour, 10_000, 1_000),
                (t0 + 2 * hour, 10_000, 1_000),
                (t0 + 3 * hour, 10_000, 1_000),
            ],
        )
        gs = grants(("A", 0.10, "2027-01-15"), ("B", 100.0, "2027-01-15"))
        # Both grants dated the same day; make them arrive after the first call.
        for g in gs:
            g["at"] = t0 + hour / 2
        charges = charge_usage(db, gs)

    first = charges[0]["parts"]
    check(
        "a call made before any grant arrived is unfunded",
        first == [(None, charges[0]["cost"])],
        str(first),
    )
    check(
        "later calls are charged to the oldest open grant",
        charges[1]["parts"][0][0] == "g0",
        str(charges[1]["parts"]),
    )
    spilled = [p for c in charges for p in c["parts"] if p[0] == "g1"]
    check("a grant that runs dry spills into the next one", bool(spilled), str(charges))
    check(
        "the small grant is spent to the cent",
        abs(gs[0]["spent"] - 0.10) < 1e-9 and gs[0]["remaining"] < 1e-9,
        f"spent={gs[0]['spent']}",
    )
    total_charged = sum(a for c in charges for _, a in c["parts"])
    check(
        "every dollar is charged exactly once",
        abs(total_charged - sum(c["cost"] for c in charges)) < 1e-9,
    )
    check(
        "nothing is unfunded once a grant covers the spend",
        all(p[0] is not None for c in charges[1:] for p in c["parts"]),
        str(charges[1:]),
    )

    print("\nattribution")
    with tempfile.TemporaryDirectory() as d:
        db = usage_db(
            Path(d),
            [
                (t0 + 10, 10_000, 1_000),
                (t0 + 20, 10_000, 1_000),
                (t0 + 40, 10_000, 1_000),
            ],
        )
        gs = grants(("A", 100.0, "2000-01-01"), ("B", 100.0, "2000-01-02"))
        charges = charge_usage(db, gs)
        nodes = [node("n1", t0 + 30, 1), node("n2", t0 + 31, 2), node("n3", t0 + 50, 3)]
        cred = attribute(nodes, charges)

    check(
        "a node carries the grant that paid for its window",
        cred["n1"]["primary"] == "g0",
        str(cred["n1"]),
    )
    check(
        "its window holds the spend that came before it",
        abs(cred["n1"]["cost"] - (charges[0]["cost"] + charges[1]["cost"])) < 1e-9,
        str(cred["n1"]),
    )
    check(
        "a node proved with no new spend still names a funder",
        cred["n2"]["primary"] == "g0" and cred["n2"]["cost"] == 0.0,
        str(cred["n2"]),
    )
    check(
        "the next window starts where the last one ended",
        abs(cred["n3"]["cost"] - charges[2]["cost"]) < 1e-9,
        str(cred["n3"]),
    )
    check(
        "no dollar is counted twice across windows",
        abs(sum(c["cost"] for c in cred.values()) - sum(c["cost"] for c in charges))
        < 1e-9,
    )

    # With no grants at all the page still works -- everything is unfunded.
    with tempfile.TemporaryDirectory() as d:
        db = usage_db(Path(d), [(t0, 10_000, 1_000)])
        charges = charge_usage(db, [])
        cred = attribute([node("n1", t0 + 1, 1)], charges)
    check(
        "no funding recorded means no name is claimed",
        cred["n1"]["primary"] is None,
        str(cred["n1"]),
    )

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
