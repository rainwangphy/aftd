"""The literature audit, counted from the records (docs/nmi-submission-plan.md,
route A; the user, 2026-10-22: no separate sample -- the daily reading of new
papers is the sample, and the denominator is counted from what it left).

From the papers the scout read to what Lean made of their claims: results
and open problems extracted, stated in Lean, proved, refuted (an `erratum`
node, or a proved refutation of a `literature` statement), dropped as
unfaithful or unformalizable. Errata are listed with their sources: each is a
claim of a paper our Lean shows false, to be confirmed with its authors
before it is reported as one. Imports (`lean_from`) are not the literature
read and are left out.
"""

from __future__ import annotations

import json
import re
import time
from collections import Counter
from pathlib import Path

ARXIV = re.compile(r"\b(\d{4}\.\d{4,5})(?:v\d+)?\b")


def _arxiv(text: str) -> str:
    m = ARXIV.search(text or "")
    return m.group(1) if m else ""


def counts(store) -> dict:
    from .open_problems import OpenProblems
    from .paper_results import PaperResults
    OpenProblems(store), PaperResults(store)  # their tables, on a fresh store
    c = store.conn
    papers = dict(c.execute("SELECT verdict, count(*) FROM scouted_papers GROUP BY 1").fetchall())
    read_ids = {r[0] for r in c.execute(
        "SELECT arxiv_id FROM scouted_papers WHERE verdict LIKE 'read%'")}
    out = {"papers_scanned": sum(papers.values()), "papers_read": len(read_ids),
           "papers_screened_out": papers.get("screened_out", 0)}
    # Results the reader extracted, and what their statements became.
    pr = Counter()
    for node, meta in c.execute("SELECT node, meta FROM paper_results"):
        n = c.execute("SELECT status FROM nodes WHERE name=?", (node,)).fetchone() if node else None
        pr["extracted"] += 1
        pr[n[0] if n else ("unformalizable" if '"unformalizable": true' in (meta or "")
                           else "not stated")] += 1
    out["paper_results"] = dict(pr)
    # Statements of the literature read (not imports), by status.
    lit, by_paper = Counter(), Counter()
    errata = []
    for name, status, meta in c.execute(
            "SELECT name, status, meta FROM nodes WHERE json_extract(meta,'$.provenance') "
            "IN ('literature','erratum') AND json_extract(meta,'$.lean_from') IS NULL"):
        m = json.loads(meta or "{}")
        src = m.get("source", "") or ""
        aid = _arxiv(src)
        if m.get("provenance") == "erratum":
            if status == "proved":
                errata.append((aid, name, src))
            continue
        lit[status] += 1
        if aid:
            by_paper[aid] += 1
    out["literature_statements"] = dict(lit)
    out["literature_papers"] = len(by_paper)
    out["errata"] = errata
    out["errata_papers"] = len({a or s for a, _, s in errata})
    ops = Counter()
    from .open_problems import OpenProblems
    o = OpenProblems(store)
    for p in o.all():
        if p.origin != "stated":
            continue
        ops["listed"] += 1
        ops[o.effective_status(p)] += 1
    out["open_problems"] = dict(ops)
    return out


def report(store, day: str = "") -> str:
    k = counts(store)
    pr, lit, ops = k["paper_results"], k["literature_statements"], k["open_problems"]
    lines = [f"# Literature audit, from the records{' (' + day + ')' if day else ''}", "",
             "Route A of docs/nmi-submission-plan.md: the daily reading of new papers is the "
             "sample. Mostly preprints, and the reader chooses what to extract, so each step "
             "below is a denominator for the next, not a random sample of the literature.", "",
             "## Papers", "",
             f"- scanned: {k['papers_scanned']}; read in full: {k['papers_read']}; "
             f"screened out: {k['papers_screened_out']}", "",
             "## Main results extracted (paper results)", "",
             f"- extracted: {pr.get('extracted', 0)}",
             f"- stated in Lean: {sum(v for s, v in pr.items() if s not in ('extracted', 'not stated', 'unformalizable'))}"
             f" (proved {pr.get('proved', 0)}, still to prove {pr.get('stated', 0) + pr.get('stuck', 0)}, "
             f"statement rejected {pr.get('rejected', 0)})",
             f"- not stated yet: {pr.get('not stated', 0)}; declared unformalizable: "
             f"{pr.get('unformalizable', 0)}", "",
             "## Every literature statement of the papers read (not imports)", "",
             f"- {sum(lit.values())} statements from {k['literature_papers']} papers: "
             + ", ".join(f"{v} {s}" for s, v in sorted(lit.items(), key=lambda x: -x[1])), "",
             "## Open problems the papers state", "",
             f"- listed: {ops.get('listed', 0)}; formalized: {ops.get('formalized', 0)}; "
             f"settled in Lean: {ops.get('settled_in_lean', 0)}", "",
             f"## Errata: claims our Lean shows false ({len(k['errata'])} in "
             f"{k['errata_papers']} papers)", "",
             "Each is to be confirmed with the paper's authors before it is reported.", ""]
    for aid, name, src in sorted(k["errata"]):
        lines.append(f"- `{name}`: {src[:240]}")
    return "\n".join(lines) + "\n"


def write(cfg, store) -> Path:
    # In state/, not export/: errata stay private until their authors confirm them.
    path = Path(cfg.db_path).parent / "literature-audit.md"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(report(store, time.strftime("%Y-%m-%d")), encoding="utf-8")
    return path
