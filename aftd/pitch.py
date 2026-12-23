"""Questions pitched by the proposing lane's sessions (Codex by default,
scripts/codex_propose.md, or Claude Code, scripts/propose_claude.sh), through
`aftd candidates pitch`.

With `question_blind_floor` set, two models first judge each pitch from its
statement alone (blind_gate.py), and what they find contrived goes no further.
The Referee scores each pitch, as it scores the Proposer's. One it passes
joins the open-problem list at once (with `propose_review`, it waits for
Claude Code's review instead), and is stated first of all the stating queue
(daily.formalize).

A pitch may come from anywhere -- the knowledge base, memory, a paper, or
nowhere (the user, 2026-10-26: "只要能提就行") -- but it says which, and a
question from the knowledge base names the nodes it rests on. Unlike the
Proposer's, a hard question is not vetoed for being hard: tractability 1 is
noted, and the score that decides leaves tractability out. A statement that
nobody proves is parked, and the parked main statements are Codex's deep
queue. Every pitch is recorded in memory with its review, kept or not.
"""
from __future__ import annotations

import re
import time
from typing import Any, Callable

from .agents.referee import DEFAULT_WEIGHTS, Referee, Review, combine
from .config import Config
from .kb import Store
from .kb.candidates import Candidates
from .kb.memory import Memory
from .kb.questions import PATTERNS

SOURCES = {
    "kb": "built on the knowledge base's own results (name them in `kb_basis`)",
    "memory": "from memory: a failed attempt, a refutation, an experiment's pattern",
    "paper": "from a paper, beyond what the paper itself asks",
    "web": "from the literature found on the web",
    "scratch": "from nowhere in particular: a question worth asking",
}
NAME = re.compile(r"^[a-z][a-z0-9_]{5,}$")
# The decision leaves tractability out: being hard is no reason to drop a question.
WEIGHTS = {**DEFAULT_WEIGHTS, "tractability": 0.0}


def refusal(it: dict, store: Store, topics: set[str]) -> str:
    """Why a pitch is malformed, or ''. Fills `it["_experiments"]`."""
    name = str(it.get("name") or "")
    if not NAME.match(name):
        return "`name`: a snake_case identifier, the Lean name the statement would get"
    if store.by_name(name) is not None:
        return f"`name`: the knowledge base already has `{name}`"
    if store.conn.execute("SELECT 1 FROM question_candidates WHERE name=?", (name,)).fetchone():
        return f"`name`: `{name}` was pitched and recorded before (`aftd candidates list --all`)"
    if it.get("topic") not in topics:
        return f"`topic` {it.get('topic')!r} is not a topic (`aftd status` lists them)"
    if len(str(it.get("question") or "").strip()) < 40:
        return "`question`: the question itself, precisely, in words"
    if it.get("source") not in SOURCES:
        return f"`source`: one of {', '.join(SOURCES)}"
    if it.get("pattern") not in PATTERNS:
        return f"`pattern`: one of {', '.join(PATTERNS)}"
    if not str(it.get("rationale") or "").strip():
        return "`rationale`: who wants the answer, and why what is known does not give it"
    basis = it.get("kb_basis") or []
    if not isinstance(basis, list) or not all(isinstance(x, str) for x in basis):
        return "`kb_basis`: a list of node names"
    if it["source"] == "kb" and not basis:
        return "a question from the knowledge base names the nodes it rests on in `kb_basis`"
    if missing := [b for b in basis if store.by_name(b) is None]:
        return f"`kb_basis`: no node {', '.join(missing)}"
    ids = it.get("evidence_ids") or []
    if not isinstance(ids, list) or not all(isinstance(x, int) for x in ids):
        return "`evidence_ids`: the experiment ids `aftd compute` printed"
    runs = []
    for aid in ids:
        row = store.conn.execute("SELECT kind, approach, meta FROM attempts WHERE id=?",
                                 (aid,)).fetchone()
        if row is None or row[0] != "experiment":
            return f"`evidence_ids`: {aid} is not a recorded experiment"
        runs.append(row)
    if not ids and not str(it.get("no_computation") or "").strip():
        return ("compute before conjecturing (`aftd compute`, cite the ids in `evidence_ids`), "
                "or say in `no_computation` why no computation bears on it")
    it["_experiments"] = runs
    return ""


def _for_referee(it: dict, store: Store) -> dict[str, Any]:
    import json

    c = {"name": it["name"], "informal": it["question"], "rationale": it.get("rationale", ""),
         "source": it.get("cited", ""), "plan": it.get("plan", ""),
         "evidence": it.get("evidence", ""), "pattern": it["pattern"],
         "no_computation": it.get("no_computation", ""), "statement": it.get("statement", ""),
         "axis": it.get("axis", ""), "delta": it.get("delta", "")}
    basis = it.get("kb_basis") or []
    c["baseline"] = it.get("baseline") or (basis[0] if basis else "")
    base = store.by_name(c["baseline"]) if c["baseline"] else None
    if base is not None:
        c["baseline_statement"] = base.statement
    c["experiments"] = []
    for _, approach, meta in it.get("_experiments", [])[:3]:
        m = json.loads(meta or "{}")
        c["experiments"].append({"question": approach, "code": m.get("code", ""),
                                 "output": m.get("output", ""),
                                 "language": m.get("language", "python")})
    return c


def _context(topic: str, items: list[dict], store: Store, memory: Memory, cfg: Config) -> str:
    parts = []
    basis = {b for it in items for b in (it.get("kb_basis") or [])}
    nodes = [n for b in sorted(basis) if (n := store.by_name(b)) is not None]
    if nodes:
        parts.append("## The knowledge base's results the questions rest on\n" + "\n".join(
            f"- `{n.name}` ({n.status}): {n.informal.strip()[:400]}" for n in nodes))
    if failed := memory.topic_failures_text(topic, limit=cfg.memory_in_prompt):
        parts.append(f"## Tried in this topic and lost\n{failed}")
    if prior := memory.search_attempts(topic=topic, kinds=("question",), limit=10):
        parts.append("## Questions reviewed in this topic before (outcome, score, critique)\n"
                     + "\n".join(memory.attempt_line(q) for q in prior))
    parts.append("These questions come from a research session, not from the Proposer. "
                 "Score tractability honestly, but a hard question is not out for being hard: "
                 "it goes to a long-term queue.")
    return "\n\n".join(parts)


def areas_for(cfg: Config, day: str) -> list[str]:
    """The topics a Claude Code session on `day` asks in: the next few in turn."""
    from datetime import date

    k, areas = cfg.propose_areas_per_session, cfg.propose_areas
    start = date.fromisoformat(day).toordinal() * k
    return list(dict.fromkeys(areas[(start + i) % len(areas)] for i in range(k))) if areas else []


def today_counts(store: Store, by: str, since: float) -> tuple[int, int]:
    """(pitches scored, questions passed) by `by` since `since`."""
    import json

    pitched = passed = 0
    for (p,) in store.conn.execute(
            "SELECT payload FROM events WHERE kind='pitch' AND agent=? AND ts>=?", (by, since)):
        pitched += 1
        passed += bool(json.loads(p).get("candidate"))
    return pitched, passed


def pitch(cfg: Config, items: list[dict], *, by: str = "codex",
          log: Callable[[str], None] = print, referee: Referee | None = None,
          panel: list | None = None) -> int:
    """Score the pitches; record the ones that pass for review. Returns how many passed."""
    from .daemon import publish_time, window_day
    from .kb.inbox import Inbox

    store = Store(cfg.db_path)
    memory = Memory(cfg, store)
    day = window_day(time.time(), cfg.daemon_publish)
    since = publish_time(day, cfg.daemon_publish) - 86400
    pitched, passed = today_counts(store, by, since)
    topics = {t["name"] for t in store.topics()}
    cands, inbox = Candidates(store), Inbox(store)  # Candidates makes its table
    good = []
    for it in items:
        if not isinstance(it, dict):
            log("not a pitch (each is an object): skipped")
            continue
        if why := refusal(it, store, topics):
            log(f"{it.get('name', '?')}: REFUSED, not scored -- {why}")
            continue
        if pitched >= cfg.propose_max_pitches:
            log(f"{it['name']}: not scored -- today's {cfg.propose_max_pitches} pitches are used")
            continue
        if passed + len(good) >= cfg.propose_max_candidates:
            # Each scored now may pass: no more are scored than may still pass.
            log(f"{it['name']}: not scored -- the day's {cfg.propose_max_candidates} questions "
                f"for review are taken ({passed} passed, {len(good)} being scored)")
            continue
        pitched += 1
        good.append(it)
    if good and cfg.question_blind_floor > 0:
        good = _blind(cfg, store, memory, good, by, log, panel)
    if not good:
        return 0
    if referee is None:
        from .llm import make_llm

        referee = Referee(cfg, cfg.referee or cfg.verifier, make_llm(cfg, log=log), log)
    n_passed = 0
    for topic in sorted({it["topic"] for it in good}):
        group = [it for it in good if it["topic"] == topic]
        reviews = referee.score(topic=topic, candidates=[_for_referee(it, store) for it in group],
                                context=_context(topic, group, store, memory, cfg))
        for it, r in zip(group, reviews):
            n_passed += _decide(cfg, store, memory, cands, inbox, it, r, by, log)
    return n_passed


def _blind(cfg, store, memory, items, by, log, panel) -> list[dict]:
    """The pitches the blind gate lets through; the others are recorded as dropped."""
    from .blind_gate import blind

    keep = []
    for it, b in zip(items, blind(cfg, [it["question"] for it in items], log=log, panel=panel)):
        if b["ok"] is None:
            log(f"{it['name']}: not scored -- the blind gate's judges did not all answer; "
                f"pitch it again later")
            continue
        it["_blind"] = b
        says = f"naturalness {b['naturalness']}, reach {b['reach']}"
        if b["ok"]:
            log(f"{it['name']}: through the blind gate ({says})")
            keep.append(it)
            continue
        log(f"NOT PASSED {it['name']}: blind gate, {says}, floor {cfg.question_blind_floor}"
            f"\n  {b['objection']}")
        try:
            memory.record_attempt(
                kind="question", outcome="below_floor", name=it["name"], agent="referee",
                approach=f"blind gate ({says}): {b['objection']}", channel=by,
                meta={"topic": it["topic"], "informal": it["question"],
                      "pattern": it["pattern"], "source": it["source"], "blind": b})
        except Exception as e:  # noqa: BLE001 -- the decision stands without its record
            log(f"could not record {it['name']} in memory: {e}")
        store.log(by, "pitch", None, name=it["name"], topic=it["topic"], source=it["source"],
                  pattern=it["pattern"], outcome="blind_gate", blind=b)
    return keep


def _decide(cfg, store, memory, cands, inbox, it, r: Review, by, log) -> int:
    if r.error:
        log(f"{it['name']}: the Referee could not run ({r.error}); pitch it again later")
        return 0
    vetoes = [v.strip() for v in r.veto.split(",") if v.strip() and v.strip() != "tractability 1"]
    score = combine(r.scores, WEIGHTS)
    hard = int(r.scores.get("tractability", 3) or 3) <= 2
    ok = not vetoes and score >= cfg.question_min_score
    # Passed but below the priority score: a plain list entry, not reviewed,
    # and not counted against the day's `propose_max_candidates`.
    listed = ok and score < cfg.question_priority_score
    outcome = ("listed" if listed else "to_review") if ok else ("vetoed" if vetoes else "below_floor")
    meta = {k: it[k] for k in ("source", "kb_basis", "pattern", "rationale", "evidence",
                               "evidence_ids", "cited", "plan", "statement", "baseline",
                               "axis", "delta") if it.get(k)}
    meta.update(by=by, review=r.to_meta(), decision_score=round(score, 3), hard=hard)
    if it.get("_blind"):
        meta["blind"] = it["_blind"]
    ref = ""
    if listed:
        c = cands.add(name=it["name"], topic=it["topic"], question=it["question"], meta=meta)
        sc = lambda d: min(5, max(1, int(r.scores.get(d, 3) or 3)))  # noqa: E731
        p = cands.adopt(c, by=f"the referee ({by}'s question)", priority=False,
                        interest=max(sc("significance"), sc("depth")),
                        tractability=sc("tractability"))
        ref = f"{c.ref} -> {p.ref}"
    elif ok:
        c = cands.add(name=it["name"], topic=it["topic"], question=it["question"], meta=meta)
        ref = c.ref
        if cfg.claude_code and cfg.propose_review:
            inbox.add("review_question", c.ref, title=c.name, from_agent=by,
                      why=(f"{by}'s question ({it['source']}, {it['pattern']}), passed by the "
                           f"Referee ({score:.2f}{', hard' if hard else ''}): {r.comment}")[:600])
        else:
            # The Referee's pass adopts it, rated by the Referee's own scores.
            sc = lambda d: min(5, max(1, int(r.scores.get(d, 3) or 3)))  # noqa: E731
            p = cands.adopt(c, by=f"the referee ({by}'s question)",
                            interest=max(sc("significance"), sc("depth")),
                            tractability=sc("tractability"))
            ref = f"{c.ref} -> {p.ref}"
    try:
        memory.record_attempt(
            kind="question", outcome=outcome, name=it["name"], agent="referee",
            approach=r.comment, channel=by,
            meta={"topic": it["topic"], "informal": it["question"], "pattern": it["pattern"],
                  "source": it["source"], "kb_basis": it.get("kb_basis") or [],
                  "evidence_ids": it.get("evidence_ids") or [], **r.to_meta()})
    except Exception as e:  # noqa: BLE001 -- the decision stands without its record
        log(f"could not record {it['name']} in memory: {e}")
    store.log("referee", "review", None, name=r.name, topic=it["topic"], by=by, **r.to_meta())
    store.log(by, "pitch", None, name=it["name"], topic=it["topic"], source=it["source"],
              pattern=it["pattern"], outcome=outcome, score=round(score, 3),
              **({"listed": ref} if listed else {"candidate": ref}))
    verdict = (f"LISTED -> {ref} (score {score:.2f} < {cfg.question_priority_score})" if listed
               else f"PASSED -> {ref}" if ok else
               f"NOT PASSED ({'vetoed: ' + ', '.join(vetoes) if vetoes else f'score {score:.2f} < {cfg.question_min_score}'})")
    log(f"{verdict}\n  {r.line()}")
    return int(ok and not listed)
