"""The technical report's numbers, from one knowledge-base snapshot.

    python3 scripts/paper_numbers.py [path/to/kb.sqlite3] [--blog state/blog]

Reads the database only. Every number in the report's Results section and in
its tables of the library comes from here, so one cutoff holds for all of them.
"""
from __future__ import annotations

import argparse
import collections
import glob
import json
import os
import sqlite3
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from aftd.kb import Store  # noqa: E402
from aftd.kb.open_problems import OpenProblems  # noqa: E402
from aftd.kb.paper_results import PaperResults  # noqa: E402
from aftd.kb.research import problem_links, research_note  # noqa: E402

THEOREMS = ("theorem", "lemma")
FRONTIER = ("operator:", "codex", "claude")


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("db", nargs="?", default="state/kb.sqlite3")
    ap.add_argument("--blog", default="state/blog")
    a = ap.parse_args()
    store = Store(Path(a.db))
    c = store.conn
    domain = dict(c.execute("SELECT name, domain FROM topics"))
    rows = c.execute("SELECT name, kind, topic, status, origin, meta FROM nodes").fetchall()

    print("## The library")
    status = collections.Counter(r[3] for r in rows)
    print("nodes by status:", dict(status))
    by_dom = collections.defaultdict(collections.Counter)
    prov = collections.Counter()
    rt = collections.Counter()
    for name, kind, topic, st, origin, meta in rows:
        if st != "proved":
            continue
        m = json.loads(meta or "{}")
        d = by_dom[domain.get(topic, "?")]
        imported = origin == "operator:import"
        d["proved"] += 1
        d["theorems"] += kind in THEOREMS
        d["imported" if imported else "here"] += 1
        if imported or kind not in THEOREMS:
            continue
        p = m.get("provenance") or "?"
        prov[p] += 1
        who = m.get("prover") or origin or ""
        tier = "frontier" if any(f in who for f in FRONTIER) else "cheap"
        if p in ("original", "erratum", "literature"):
            rt[(tier, p, "all")] += 1
            rt[(tier, p, "roundtrip")] += bool(m.get("roundtrip"))
    tot = collections.Counter()
    for dom, d in sorted(by_dom.items(), key=lambda kv: -kv[1]["proved"]):
        print(f"  {dom:40s} proved {d['proved']:6d}  theorems {d['theorems']:6d}  "
              f"here {d['here']:5d}  imported {d['imported']:5d}")
        tot.update(d)
    print("  total", dict(tot))
    print("theorems stated here by provenance:", dict(prov))
    print("edges from proved nodes:", c.execute(
        "SELECT COUNT(*) FROM edges e JOIN nodes n ON n.id=e.src WHERE n.status='proved'"
    ).fetchone()[0] if "src" in [x[1] for x in c.execute("PRAGMA table_info(edges)")] else
        c.execute("SELECT COUNT(*) FROM edges").fetchone()[0])
    print("round trip on stated-here proved theorems (tier, provenance):")
    for k in sorted({(t, p) for t, p, _ in rt}):
        print(f"  {k}: {rt[(*k, 'roundtrip')]} of {rt[(*k, 'all')]}")

    print("\n## The open-problem list")
    ops = OpenProblems(store)
    entries = ops.all()
    print("entries:", len(entries), dict(collections.Counter(p.origin for p in entries)))
    for origin in sorted({p.origin for p in entries}):
        print(f"  {origin}:", dict(collections.Counter(
            ops.effective_status(p) for p in entries if p.origin == origin)))
    print("papers screened:", c.execute("SELECT COUNT(*) FROM scouted_papers").fetchone()[0],
          dict(c.execute("SELECT verdict, COUNT(*) FROM scouted_papers GROUP BY verdict")))
    prs = PaperResults(store)
    res = prs.all()
    print("paper results:", len(res), dict(collections.Counter(prs.effective_status(r) for r in res)))

    print("\n## Research-level")
    links = problem_links(ops)
    nodes = [store.by_name(r[0]) for r in rows if r[3] == "proved" and r[1] in THEOREMS]
    cand = [n for n in nodes if n is not None and research_note(n, links)]
    print("candidates (a reason recorded):", len(cand))
    print("  of them settling a list entry posed in a paper:", sum(
        1 for n in cand if links.get(n.name, ("", "", ""))[2] in ("statement", "negation")
        and next((p for p in entries if p.ref == links[n.name][0]), None) is not None
        and next(p for p in entries if p.ref == links[n.name][0]).origin == "stated"))
    print("  with an approved post:", sum(bool(n.meta.get("blog_approved")) for n in cand))
    print("  tiers:", dict(collections.Counter(n.meta.get("tier") or "-" for n in cand
                                               if n.meta.get("blog_approved"))))
    posts = []
    for f in sorted(glob.glob(os.path.join(a.blog, "*.json"))):
        try:
            p = json.load(open(f))
        except (OSError, ValueError):
            continue
        if isinstance(p, dict):
            posts.append((os.path.basename(f)[:-5], p.get("status"), p.get("tier")))
    print("blog posts:", dict(collections.Counter(s for _, s, _ in posts)))
    print("  approved by tier:", dict(collections.Counter(t for _, s, t in posts if s == "approved")))
    for slug, s, t in posts:
        if s == "approved":
            print("   ", slug, t)

    print("\n## Work done (memory and inbox)")
    print("prove attempts by outcome:", dict(c.execute(
        "SELECT outcome, COUNT(*) FROM attempts WHERE kind='prove' GROUP BY outcome")))
    print("questions by outcome:", dict(c.execute(
        "SELECT outcome, COUNT(*) FROM attempts WHERE kind='question' GROUP BY outcome")))
    print("inbox by agent, kind, status:")
    cols = [x[1] for x in c.execute("PRAGMA table_info(inbox)")]
    who = "taken_by" if "taken_by" in cols else ("agent" if "agent" in cols else "''")
    for r in c.execute(f"SELECT {who}, kind, status, COUNT(*) FROM inbox GROUP BY 1,2,3"):
        print("  ", tuple(r))
    return 0


if __name__ == "__main__":
    sys.exit(main())
