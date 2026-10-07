#!/usr/bin/env python3
"""Write the knowledge base as a JSON snapshot the public site is built from.

The database, the Lean REPL and the API keys all live on the machine that runs
the loop; the site is built by GitHub Actions, which has none of them. This is
the hand-off: everything the site shows, and nothing it does not, in one file
that is committed next to the Lean sources it describes.

    python3 scripts/snapshot.py                   # -> platform/web/data/kb.json
    python3 platform/web/build.py --out _site    # preview the site locally

`scripts/publish.py` calls this and writes the snapshot straight into the
public repository, where it is committed. Its diff there is the public record
of what a run added, and every declaration in it can be checked against
`lean/AFTD/Kb/` by anyone with `lake build` -- the site never asks to be taken
at its word.

A node is tied to a community problem by `meta["problem"]`, the number of the
GitHub issue it answers. Proved declarations are always included; unproved
ones are included too (without their failed attempts) so the site can say
what is open and where help is wanted. Rejected nodes are left out.
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from aftd.agents.interpreter import Interpretation  # noqa: E402
from aftd.config import Config, TRUSTED_AXIOMS  # noqa: E402
from aftd.kb import OpenProblems  # noqa: E402
from aftd.kb.curriculum import DOMAINS  # noqa: E402
from aftd.lean import DEFINITION_KINDS, module_of  # noqa: E402
from board import collect  # noqa: E402

SCHEMA = 1


def problem_of(n) -> int | None:
    """The issue a node answers, if any. Tolerates "#12" and "12" as well as 12."""
    raw = (n.meta or {}).get("problem")
    if raw is None or raw == "":
        return None
    try:
        return int(str(raw).lstrip("#"))
    except ValueError:
        return None


def explanation(n) -> dict | None:
    """The proof in words, with each step's Lean lines resolved -- or nothing.

    `Interpretation.of` already refuses an explanation written for an earlier
    version of the source, so a stale one never reaches the site.
    """
    it = Interpretation.of(n)
    if it is None:
        return None
    src = n.source().rstrip("\n").split("\n")
    return {
        "summary": it.summary,
        "steps": [
            {
                "claim": s.claim,
                "explanation": s.explanation,
                "lemmas": list(s.lemmas),
                "automation": bool(s.automation),
                "code": "\n".join(src[max(0, s.start_line - 1) : s.end_line]),
            }
            for s in it.steps
        ],
        "glossary": dict(it.glossary),
        "caveats": list(it.caveats) + [f"Unresolved check: {x}" for x in it.issues],
        "disclaimer": it.disclaimer(),
    }


def lean_path(name: str, domain: str) -> str:
    """Repository path of a declaration's module, if it has been written out."""
    rel = "lean/" + module_of(name, domain).replace(".", "/") + ".lean"
    return rel if (ROOT / rel).is_file() else ""


def snapshot(cfg: Config, funding_path: Path) -> dict:
    d = collect(cfg, funding_path)
    store = d["store"]
    topics = d["topics"]

    def domain_of(topic: str) -> str:
        return topics.get(topic, {}).get("domain") or ""

    decls = []
    for seq, n in enumerate(d["nodes"], start=1):
        meta = n.meta or {}
        axioms = [a.strip() for a in (n.axioms or "").split(",") if a.strip()]
        rt = meta.get("roundtrip") or {}
        dom = domain_of(n.topic)
        decls.append(
            {
                "name": n.name,
                "kind": n.kind,
                "is_def": n.kind in DEFINITION_KINDS,
                "topic": n.topic,
                "domain": dom,
                "seq": seq,
                "informal": (n.informal or "").strip(),
                "statement": n.statement.strip(),
                "source": n.source().strip(),
                "axioms": axioms,
                "clean": bool(axioms) and all(a in TRUSTED_AXIOMS for a in axioms),
                "deps": [x.name for x in store.direct_deps(n.id)],
                "used_by": [
                    x.name for x in store.dependents(n.id) if x.status == "proved"
                ],
                "lean_path": lean_path(n.name, dom),
                "proved_at": round(n.updated_at),
                "provenance": meta.get("provenance") or "",
                "citation": (meta.get("source") or meta.get("citation") or "").strip(),
                # Whose Lean it is, when it was written elsewhere (aftd/kb/lean_import.py).
                "lean_from": meta.get("lean_from") or None,
                "reading": (rt.get("reading") or "").strip(),
                "roundtrip": rt.get("verdict") or "",
                "explanation": explanation(n),
                "funder": d["credit"].get(n.id, {}).get("primary") or "",
                "problem": problem_of(n),
            }
        )

    open_nodes = []
    for n in store.nodes():
        if n.status in ("proved", "rejected"):
            continue
        open_nodes.append(
            {
                "name": n.name,
                "kind": n.kind,
                "status": n.status,
                "topic": n.topic,
                "domain": domain_of(n.topic),
                "informal": (n.informal or "").strip(),
                "statement": n.statement.strip(),
                "attempts": n.attempts,
                "deps": [x.name for x in store.direct_deps(n.id)],
                "problem": problem_of(n),
                "provenance": (n.meta or {}).get("provenance") or "",
                "citation": ((n.meta or {}).get("source") or "").strip(),
                "created": round(n.created_at),
            }
        )
    open_nodes.sort(key=lambda x: (x["domain"], x["topic"], x["name"]))

    proved_by_topic: dict[str, int] = {}
    for x in decls:
        proved_by_topic[x["topic"]] = proved_by_topic.get(x["topic"], 0) + 1
    domains = []
    for dom in DOMAINS:
        domains.append(
            {
                "name": dom.name,
                "title": dom.title,
                "description": dom.description,
                "topics": [
                    {
                        "name": t.name,
                        "title": (topics.get(t.name) or {}).get("title") or t.name,
                        "target": (topics.get(t.name) or {}).get("target") or 0,
                        "proved": proved_by_topic.get(t.name, 0),
                    }
                    for t in dom.topics
                ],
            }
        )

    grants = [
        {
            k: (round(g[k], 4) if isinstance(g[k], float) else g[k])
            for k in ("id", "funder", "amount", "at_text", "note", "url", "spent",
                      "remaining", "results")
        }
        for g in d["grants"]
    ]
    # The open-problem list, minus what was dropped. Its status is the derived
    # one: "settled_in_lean" only when a linked statement or negation theorem
    # is proved. Links name only nodes the snapshot itself publishes.
    ops = OpenProblems(store)
    shown = {x["name"] for x in decls} | {x["name"] for x in open_nodes}
    literature = []
    for p in ops.all():
        st = ops.effective_status(p)
        if st == "dropped":
            continue
        literature.append(
            {
                "id": p.id,
                "ref": p.ref,
                "title": p.title,
                "statement": p.statement,
                "status": st,
                "topic": p.topic,
                "domain": domain_of(p.topic),
                "source": p.source,
                "source_title": p.source_title,
                "location": p.location,
                "rationale": p.rationale,
                "links": [l for l in p.links if l.get("node") in shown],
                "added": round(p.found_at),
            }
        )

    rejected = sum(1 for n in store.nodes(status="rejected"))
    return {
        "schema": SCHEMA,
        "generated": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "trusted_axioms": sorted(TRUSTED_AXIOMS),
        "totals": {
            "declarations": len(decls),
            "definitions": sum(1 for x in decls if x["is_def"]),
            "theorems": sum(1 for x in decls if not x["is_def"]),
            "topics": len(proved_by_topic),
            "domains": len({x["domain"] for x in decls if x["domain"]}),
            "open": len(open_nodes),
            "rejected": rejected,
            "spend": round(d["spend"], 2),
            "funded": round(d["funded"], 2),
            "currency": d["currency"],
            "tokens": d["tokens"],
            "models": d["models"],
            "first": round(d["first"]),
            "last": round(d["last"]),
        },
        "domains": domains,
        "declarations": decls,
        "open": open_nodes,
        "literature": literature,
        "grants": grants,
    }


def write(snap: dict, out: Path) -> None:
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(
        json.dumps(snap, ensure_ascii=False, indent=1) + "\n", encoding="utf-8"
    )


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=str(ROOT / "platform" / "web" / "data" / "kb.json"))
    ap.add_argument("--config", default=None)
    ap.add_argument("--funding", default=str(ROOT / "funding.json"))
    args = ap.parse_args()
    snap = snapshot(Config.load(args.config), Path(args.funding))
    out = Path(args.out)
    write(snap, out)
    t = snap["totals"]
    linked = sum(
        1 for x in snap["declarations"] + snap["open"] if x["problem"] is not None
    )
    print(
        f"wrote {out}  ({t['declarations']} declarations, {t['open']} open, "
        f"{linked} tied to a community problem)"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
