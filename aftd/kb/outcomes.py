"""What became of the questions AFTD raised itself (the proposing lane).

The Referee passes nearly every pitch (35 of 35 on 1-2 November), so its
score says little about which questions pay off. This looks back instead: for
each question adopted or listed, how far its list entry got -- stated in Lean,
a partial result proved, settled in Lean, a research-level post -- grouped by
the pitch's source and pattern, for questions at least `min_age` days old.
`aftd candidates outcomes --write` puts it in state/question_outcomes.md,
which scripts/codex_propose.md has the proposing session read first.
"""

from __future__ import annotations

import time
from collections import defaultdict
from dataclasses import dataclass, field
from pathlib import Path

from .candidates import Candidates
from .open_problems import SETTLING_KINDS, OpenProblems

STAGES = ("waiting", "stated", "partial", "settled")


@dataclass
class Outcome:
    ref: str            # QC-n
    op: str             # OP-n
    title: str
    source: str
    pattern: str
    listed: bool        # a plain list entry (below question_priority_score)
    age_days: float
    stage: str          # STAGES
    proved: int = 0     # linked theorems proved
    posts: list[str] = field(default_factory=list)  # tiers of approved posts


def outcomes(store, posts=(), now: float | None = None) -> list[Outcome]:
    """One per question adopted or listed, oldest first. `posts`: the blog's
    posts (agents/blog.py `all_posts`), for the research-level ones."""
    now = time.time() if now is None else now
    ops = OpenProblems(store)
    tiers: dict[str, list[str]] = defaultdict(list)
    for p in posts:
        if p.status == "approved" and p.problem.get("ref"):
            tiers[p.problem["ref"]].append(p.tier or "?")
    out = []
    for c in Candidates(store).all():
        if c.status not in ("adopted", "listed") or not c.note.startswith("OP-"):
            continue
        p = ops.get(c.note.split()[0])
        if p is None:
            continue
        proved = 0
        for link in p.links:
            n = store.by_name(link.get("node", ""))
            if n is not None and n.status == "proved" and n.kind in SETTLING_KINDS:
                proved += 1
        eff = ops.effective_status(p)
        stage = ("settled" if eff == "settled_in_lean" else "partial" if proved
                 else "stated" if ops.has_statement(p) else "waiting")
        out.append(Outcome(ref=c.ref, op=p.ref, title=p.title, source=c.meta.get("source", "?"),
                           pattern=c.meta.get("pattern", "?"), listed=c.status == "listed",
                           age_days=(now - (c.decided_at or c.created_at)) / 86400,
                           stage=stage, proved=proved, posts=tiers.get(p.ref, [])))
    return sorted(out, key=lambda o: -o.age_days)


def _table(rows: list[Outcome], key) -> list[str]:
    groups: dict[str, list[Outcome]] = defaultdict(list)
    for o in rows:
        groups[key(o)].append(o)
    lines = ["| | questions | stated | partial result | settled | research posts |",
             "|---|---|---|---|---|---|"]
    for k, g in sorted(groups.items(), key=lambda kv: -len(kv[1])):
        n = len(g)
        at = lambda *st: sum(1 for o in g if o.stage in st)
        posts = [t for o in g for t in o.posts]
        lines.append(f"| {k} | {n} | {at('stated', 'partial', 'settled')} | "
                     f"{at('partial', 'settled')} | {at('settled')} | "
                     f"{len(posts)}{' (' + ', '.join(sorted(posts)) + ')' if posts else ''} |")
    return lines


def report(rows: list[Outcome], min_age: float = 3.0, day: str = "") -> str:
    """The markdown for state/question_outcomes.md."""
    old = [o for o in rows if o.age_days >= min_age]
    out = [f"# What became of the questions raised{' (' + day + ')' if day else ''}", "",
           f"{len(rows)} questions adopted or listed; {len(old)} are at least {min_age:g} days "
           "old and counted below. Stages: stated in Lean, a partial result proved, the "
           "question settled in Lean; research posts are approved blog posts (tier).", ""]
    if not old:
        return "\n".join(out + ["Nothing old enough yet."]) + "\n"
    out += ["## By source", ""] + _table(old, lambda o: o.source) + [""]
    out += ["## By pattern", ""] + _table(old, lambda o: o.pattern) + [""]
    out += ["## Adopted vs listed", ""] + _table(
        old, lambda o: "listed" if o.listed else "adopted") + [""]
    good = [o for o in rows if o.posts or o.stage == "settled"]  # young ones too
    if good:
        out += ["## The ones that paid off", ""]
        out += [f"- {o.op} ({o.source}, {o.pattern}): {o.title} -- {o.stage}"
                f"{', posts ' + ', '.join(o.posts) if o.posts else ''}" for o in good] + [""]
    stale = [o for o in old if o.stage in ("waiting", "stated") and o.age_days >= 7]
    if stale:
        out += [f"## A week or more and nothing proved ({len(stale)})", ""]
        out += [f"- {o.op} ({o.source}, {o.pattern}): {o.title} -- {o.stage}"
                for o in stale[:15]] + [""]
    return "\n".join(out)


def write(cfg, store, posts=(), day: str = "") -> Path:
    path = Path(cfg.db_path).parent / "question_outcomes.md"
    path.write_text(report(outcomes(store, posts), day=day), encoding="utf-8")
    return path
