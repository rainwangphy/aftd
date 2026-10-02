"""Curriculum / domain-layer tests. No Lean and no API key needed -- runs in a second."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb.curriculum import DOMAINS, DOMAIN_NAMES, all_topics, install, topics_of
from aftd.kb import Store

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


def main() -> int:
    db = Path(tempfile.mkdtemp()) / "kb.sqlite3"
    store = Store(db)

    check(
        "tcs is one domain among several",
        "tcs" in DOMAIN_NAMES and len(DOMAINS) > 1,
        str(DOMAIN_NAMES),
    )
    names = [t.name for _, t in all_topics()]
    check("topic names are globally unique", len(names) == len(set(names)))
    check(
        "every topic has a positive target", all(t.target > 0 for _, t in all_topics())
    )
    check(
        "every domain carries a Mathlib hint",
        all(d.mathlib_hint.strip() for d in DOMAINS),
    )

    install(store)
    check("all topics installed", len(store.topics()) == len(names))
    check(
        "domain roll-up covers every domain",
        {d["domain"] for d in store.domains()} == set(DOMAIN_NAMES),
    )
    check(
        "topics filter by domain",
        {t["name"] for t in store.topics(["tcs"])} == set(topics_of(["tcs"])),
    )
    check(
        "topic -> domain lookup",
        store.topic_domain("convex_analysis") == "optimization",
    )

    # Nodes are filtered by domain through their topic.
    store.add_node(
        name="n_tcs", kind="theorem", topic="automata", statement="x", status="stated"
    )
    store.add_node(
        name="n_opt", kind="theorem", topic="lp_duality", statement="x", status="stated"
    )
    check(
        "node listing scopes to a domain",
        [n.name for n in store.nodes(domains=["tcs"])] == ["n_tcs"],
    )
    check(
        "ready queue scopes to a domain",
        [n.name for n in store.ready_to_prove(domains=["optimization"])] == ["n_opt"],
    )
    check(
        "coverage scopes to a domain",
        {r["name"] for r in store.coverage(["optimization"])}
        == set(topics_of(["optimization"])),
    )

    # A renamed/removed topic must not linger and skew coverage.
    store.upsert_topic("obsolete_topic", domain="tcs", target=10)
    pruned = install(store)
    check("stale topics are pruned", "obsolete_topic" in pruned, str(pruned))
    store.upsert_topic("obsolete_but_used", domain="tcs", target=10)
    store.add_node(
        name="n_keep",
        kind="theorem",
        topic="obsolete_but_used",
        statement="x",
        status="proved",
    )
    pruned = install(store)
    check(
        "a stale topic that still has nodes is kept",
        "obsolete_but_used" not in pruned
        and any(t["name"] == "obsolete_but_used" for t in store.topics()),
    )

    cfg = Config()
    check(
        "default config activates tcs only",
        cfg.active_domains == ["tcs"],
        str(cfg.active_domains),
    )

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
