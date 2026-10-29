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
import gzip
import json
import re
import sys
import time
from pathlib import Path
from urllib.parse import quote

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))

from aftd.agents.interpreter import Interpretation, stored_trace  # noqa: E402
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
    if it is None or not it.steps:
        return None
    src = n.source().rstrip("\n").split("\n")
    shown = n.source().strip().split("\n")  # the snapshot's `source`
    steps = []
    for s in it.steps:
        a, b = max(0, s.start_line - 1), s.end_line
        code = "\n".join(src[a:b])
        step = {
            "claim": s.claim,
            "explanation": s.explanation,
            "lemmas": list(s.lemmas),
            "automation": bool(s.automation),
            # Where those lines are in `source`, so the page can point at them.
            "lines": [s.start_line, s.end_line],
        }
        # The lines themselves only when `source` would not give them back
        # (platform/web/build.py `step_code`): on 29 October the copies were
        # 26 MB of a kb.json past GitHub's 100 MB limit, and the push failed.
        if "\n".join(shown[a:b]) != code:
            step["code"] = code
        steps.append(step)
    return {
        "summary": it.summary,
        "steps": steps,
        "glossary": dict(it.glossary),
        "caveats": list(it.caveats) + [f"Unresolved check: {x}" for x in it.issues],
        "disclaimer": it.disclaimer(),
    }


_SAFE_NAME = re.compile(r"^[A-Za-z0-9_]+$")


def trace_file(name: str) -> str:
    """The file a declaration's trace is written to under `data/traces/`:
    its name as the site spells it in a URL (`slug` in platform/web/build.py,
    which looks for it there)."""
    return (name if _SAFE_NAME.match(name) else quote(name, safe="")) + ".json"


def trace_of(store, n) -> dict | None:
    """The tactic trace of a proved theorem, for the page's proof stepper --
    or nothing, if none was taken from its current source. Each trace is a
    file of its own (`write_traces`): together they are larger than the rest
    of the snapshot, and a page loads only its own."""
    t = stored_trace(store, n)
    if not t or not t.get("steps"):
        return None
    return {"name": n.name, **t}


def write_traces(traces: dict[str, dict], out_dir: Path) -> tuple[int, int]:
    """One file per traced declaration in `out_dir`, and no file for anything
    else: a trace whose declaration is gone, or now has none, is removed.
    Unchanged files are not rewritten. Returns (written, removed)."""
    out_dir.mkdir(parents=True, exist_ok=True)
    want = {}
    for name, t in traces.items():
        want[trace_file(name)] = json.dumps(t, ensure_ascii=False, separators=(",", ":")) + "\n"
    written = removed = 0
    for f in out_dir.glob("*.json"):
        if f.name not in want:
            f.unlink()
            removed += 1
    for fname, text in want.items():
        p = out_dir / fname
        try:
            if p.read_text(encoding="utf-8") == text:
                continue
        except OSError:
            pass
        p.write_text(text, encoding="utf-8")
        written += 1
    return written, removed


def lean_path(name: str, domain: str) -> str:
    """Repository path of a declaration's module, if it has been written out."""
    rel = "lean/" + module_of(name, domain).replace(".", "/") + ".lean"
    return rel if (ROOT / rel).is_file() else ""


def snapshot(cfg: Config, funding_path: Path, traces: dict | None = None) -> dict:
    """The snapshot. Pass a dict as `traces` to have it filled with every
    declaration's tactic trace, by name, for `write_traces`."""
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
        tr = trace_of(store, n)
        if tr is not None and traces is not None:
            traces[n.name] = tr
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
                # Only what is proved: a decomposition's lemmas left unproved
                # (lemma_of) cannot be in a verified proof, nor on the site.
                "deps": [x.name for x in store.direct_deps(n.id) if x.status == "proved"],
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
                # Lean's goals before and after each tactic, in a file of its
                # own (data/traces/); here only whether there is one.
                "trace": (
                    {"steps": len(tr["steps"]), "truncated": bool(tr.get("truncated"))}
                    if tr else None
                ),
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
                "origin": p.origin,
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
    """`out` gzipped when it ends in .gz: the snapshot passed GitHub's 100 MB
    file limit on 29 October, and gzip takes it to an eighth. No timestamp in
    the gzip header, so an unchanged snapshot is the same bytes."""
    out.parent.mkdir(parents=True, exist_ok=True)
    text = (json.dumps(snap, ensure_ascii=False, indent=1) + "\n").encode("utf-8")
    out.write_bytes(gzip.compress(text, compresslevel=9, mtime=0) if out.suffix == ".gz" else text)


def read(data: bytes) -> dict:
    """A snapshot as `write` left it, gzipped or not."""
    return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--out", default=str(ROOT / "platform" / "web" / "data" / "kb.json.gz"))
    ap.add_argument("--config", default=None)
    ap.add_argument("--funding", default=str(ROOT / "funding.json"))
    ap.add_argument("--traces", default=None,
                    help="directory for the per-declaration proof traces "
                    "(default: traces/ beside --out)")
    args = ap.parse_args()
    traces: dict[str, dict] = {}
    snap = snapshot(Config.load(args.config), Path(args.funding), traces=traces)
    out = Path(args.out)
    write(snap, out)
    tdir = Path(args.traces) if args.traces else out.parent / "traces"
    written, removed = write_traces(traces, tdir)
    print(f"wrote {tdir}  ({len(traces)} proof traces: {written} new or changed, "
          f"{removed} removed)")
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
