"""Campaigns: the statements chosen for a top-tier result (`cfg.codex_campaign`,
the user, 2026-10-28: "aftd的下一个目标就是生成一个top tier的结果").

Each has a deep item always waiting for Codex (kb/inbox.py `campaign_fill`),
the campaigns taking turns, and a blueprint, `state/campaigns/<name>.md`: the
route from the main statement down to the lemmas it needs, by knowledge-base
name, with the bottleneck and what failed. Every session reads it first and
leaves it current; the lemmas it names that the agents can finish are theirs
to prove meanwhile. `aftd campaign` shows where each one stands, so a week of
sessions that moved nothing is seen and the route, or the problem, changed.
"""

from __future__ import annotations

import json
import re
import time
from dataclasses import dataclass, field
from pathlib import Path

BLUEPRINT_DIR = Path("state") / "campaigns"


def blueprint_path(cfg, name: str) -> Path:
    return Path(cfg.root) / BLUEPRINT_DIR / f"{name}.md"


def blueprint_lemmas(text: str) -> list[str]:
    """The knowledge-base names a blueprint mentions, in `backticks`."""
    seen: dict[str, None] = {}
    for m in re.finditer(r"`([A-Za-z_][A-Za-z0-9_.']*)`", text):
        seen.setdefault(m.group(1), None)
    return list(seen)


def route_lemmas(text: str) -> list[str]:
    """The names on the blueprint's route (its `## Route` section), else every
    name it mentions: the lemmas the main statement is said to need."""
    m = re.search(r"^## Route\s*$(.*?)(?=^## |\Z)", text, re.M | re.S)
    return blueprint_lemmas(m.group(1) if m else text)


def _section(text: str, title: str) -> str | None:
    m = re.search(rf"^## {title}\s*$(.*?)(?=^## |\Z)", text, re.M | re.S)
    return m.group(1) if m else None


def bottleneck_lemmas(text: str) -> list[str]:
    """The statements the blueprint names as its bottleneck: the names on the
    `Lean:` line that opens its `## Bottleneck` section (scripts/codex_deep.md);
    [] when it names none."""
    sec = _section(text, "Bottleneck") or ""
    m = re.search(r"^\s*(?:[-*]\s*)?Lean\s*:(.*)$", sec, re.M)
    return blueprint_lemmas(m.group(1)) if m else []


def _statuses(store, names, skip: str) -> dict[str, str]:
    out = {}
    for x in names:
        n = store.by_name(x)
        if n is not None and x != skip:
            out[x] = n.status
    return out


def route_snapshot(store, cfg, name: str) -> dict[str, str]:
    """Each route lemma in the knowledge base -> its status now."""
    p = blueprint_path(cfg, name)
    if not p.exists():
        return {}
    text = p.read_text(errors="replace")
    sec = _section(text, "Route")
    return _statuses(store, blueprint_lemmas(sec if sec is not None else text), name)


def bottleneck_snapshot(store, cfg, name: str) -> dict[str, str]:
    """The bottleneck statements in the knowledge base -> their status now,
    taken when a session starts."""
    p = blueprint_path(cfg, name)
    if not p.exists():
        return {}
    return _statuses(store, bottleneck_lemmas(p.read_text(errors="replace")), name)


def lean_mark(store, snapshot: dict[str, str], t0: float, t1: float) -> str:
    """Lean's mark for one session, not its note's: "moved" when a bottleneck
    statement open at its start (`snapshot`) was proved -- the step, or the
    negation the blueprint names beside it, refuting it -- between
    `t0` (its start) and `t1` (the next session's start, or now), else
    "unchanged" -- also when the blueprint named no bottleneck statement.
    Lemmas around the bottleneck do not count (earlier campaigns proved 26 of
    27 and left the main question where it was). The user, 2026-11-27, after
    three campaigns ran 15 sessions (50-60 h) each, every note saying
    "moved", none near its main statement."""
    ids = [n.id for x, st in snapshot.items()
           if st not in ("proved", "rejected") and (n := store.by_name(x)) is not None]
    if not ids:
        return "unchanged"
    marks = ",".join("?" * len(ids))
    hit = store.conn.execute(
        f"SELECT 1 FROM events WHERE kind = 'node_proved' "
        f"AND node_id IN ({marks}) AND ts >= ? AND ts < ? LIMIT 1",
        [*ids, t0, t1]).fetchone()
    return "moved" if hit else "unchanged"


@dataclass
class Campaign:
    name: str
    status: str = ""                 # the main statement's, "" if not in the KB
    sessions: int = 0                # Codex deep sessions taken
    hours: float = 0.0
    last_closed: float = 0.0         # when the last session ended
    blueprint: Path | None = None
    blueprint_mtime: float = 0.0
    lemmas: dict[str, str] = field(default_factory=dict)  # name -> status
    open_items: int = 0              # prove items on its lemmas, waiting
    last_note: str = ""
    marks: list[str] = field(default_factory=list)  # each closed session's bottleneck mark
    # Where each mark came from: "lean" (lean_mark) or "note" (a session
    # taken before bottleneck snapshots, 2026-11-27, read from its note).
    mark_sources: list[str] = field(default_factory=list)
    harvested: bool = False          # its harvest session has ended
    # The proved refutation of the main statement (its `disproved_by`), or "":
    # a refuted goal stays `stuck` in the KB but the campaign is over.
    refuted_by: str = ""

    @property
    def settled(self) -> str:
        """How the main statement got settled, or "": proved, rejected or refuted."""
        if self.status in ("proved", "rejected"):
            return self.status
        return f"refuted by {self.refuted_by}" if self.refuted_by else ""

    def counts(self) -> dict[str, int]:
        out: dict[str, int] = {}
        for s in self.lemmas.values():
            out[s] = out.get(s, 0) + 1
        return out


def campaigns(store, cfg) -> list[Campaign]:
    out = []
    for name in cfg.codex_campaign or []:
        c = Campaign(name)
        n = store.by_name(name)
        c.status = n.status if n else ""
        if n is not None and (r := n.meta.get("disproved_by")):
            refutation = store.by_name(str(r))
            c.refuted_by = str(r) if refutation is not None and refutation.status == "proved" else ""
        rows = store.conn.execute(
            "SELECT taken_at, closed_at, note, json_extract(meta,'$.harvest'), "
            "json_extract(meta,'$.bottleneck_at_take') FROM inbox "
            "WHERE kind='deep' AND ref=? AND taken_at > 0 ORDER BY taken_at", (name,)).fetchall()
        c.harvested = any(h and cl for _, cl, _, h, _ in rows)
        rows = [(r[0], r[1], r[2], r[4]) for r in rows if not r[3]]
        c.sessions = len(rows)
        c.hours = sum(((cl or time.time()) - t) for t, cl, _, _ in rows) / 3600
        starts = [r[0] for r in rows]
        done = [(i, r) for i, r in enumerate(rows) if r[1]]
        for i, (t0, _, note, snap) in done:
            try:
                snap = json.loads(snap) if snap else None
            except ValueError:
                snap = None
            if isinstance(snap, dict):
                t1 = starts[i + 1] if i + 1 < len(starts) else time.time()
                c.marks.append(lean_mark(store, snap, t0, t1))
                c.mark_sources.append("lean")
            else:
                c.marks.append(bottleneck_mark(note))
                c.mark_sources.append("note")
        done = [r for _, r in done]
        if done:
            c.last_closed = done[-1][1] or 0.0
            c.last_note = (done[-1][2] or "").strip()
        p = blueprint_path(cfg, name)
        if p.exists():
            c.blueprint, c.blueprint_mtime = p, p.stat().st_mtime
            for lemma in blueprint_lemmas(p.read_text(errors="replace")):
                m = store.by_name(lemma)
                if m is not None and lemma != name:
                    c.lemmas[lemma] = m.status
        if c.lemmas:
            marks = ",".join("?" * len(c.lemmas))
            c.open_items = store.conn.execute(
                f"SELECT count(*) FROM inbox WHERE kind='prove' AND status IN ('open','taken') "
                f"AND ref IN ({marks})", list(c.lemmas)).fetchone()[0]
        out.append(c)
    return out


MARK = re.compile(r"bottleneck\W{0,3}:\W{0,3}(moved|unchanged)", re.I)


def bottleneck_mark(note: str | None) -> str:
    """"moved" or "unchanged", as a session's note says ("Bottleneck: moved --
    ..."), "" when it does not say: counted as unchanged."""
    m = MARK.search(note or "")
    return m.group(1).lower() if m else ""


def stalled(c: Campaign, cfg) -> str:
    """Why a campaign should end, or "": the main statement unsettled, past
    `codex_deep_sessions` with the last `campaign_stall_sessions` sessions
    leaving the bottleneck where it was, or at `campaign_max_sessions`. Not
    tied to `codex_give_up_stuck` (stuck plain proofs): turning that off on
    2026-11-11 must not revive campaigns already harvested. One in
    `campaign_keep` never ends this way."""
    if c.settled or c.name in cfg.campaign_keep:
        return ""
    if c.sessions >= cfg.campaign_max_sessions:
        return f"{c.sessions} sessions (campaign_max_sessions)"
    k = max(1, cfg.campaign_stall_sessions)
    if c.sessions >= cfg.codex_deep_sessions and len(c.marks) >= k \
            and "moved" not in c.marks[-k:]:
        return f"the bottleneck did not move in the last {k} session(s)"
    return ""


def harvest_due(c: Campaign, cfg) -> bool:
    """Stalled, and the last session that finishes its partial results
    (`campaign_harvest`) has not run yet."""
    return bool(cfg.campaign_harvest) and not c.harvested and bool(stalled(c, cfg))


def given_up(c: Campaign, cfg) -> bool:
    """Ended without a result: stalled (`stalled`) and harvested, if
    `campaign_harvest` (kb/inbox.py `campaign_fill` adds no more)."""
    return bool(stalled(c, cfg)) and (c.harvested or not cfg.campaign_harvest)


def active(store, cfg) -> list[Campaign]:
    """The campaigns still worked: in the KB, not settled (proved, rejected or
    refuted), not given up."""
    return [c for c in campaigns(store, cfg)
            if c.status and not c.settled and not given_up(c, cfg)]


def paused(store, cfg, cs: list[Campaign] | None = None) -> set[str]:
    """The campaigns waiting their turn: of those that have finished
    `campaign_long_sessions` sessions and are still unsettled, all but
    `campaign_long_slots`. A paused one keeps its blueprint and notes but
    holds no slot, and no session takes its item. The one a session works now
    goes on, then the one with the fewest sessions, so that they take turns.
    One whose harvest session is due is ending, and never waits; one in
    `campaign_keep` never waits either and is not counted.

    The stall rule does not do this: a session that proves the one step it
    named counts as moved, however far the main statement is (2026-12-17: nine
    sessions each, all "moved", while no new goal started for two days; two of
    the four top results of 13-15 December took one session on a new goal)."""
    if cfg.campaign_long_sessions <= 0:
        return set()
    long = [c for c in (active(store, cfg) if cs is None else cs)
            if len(c.marks) >= cfg.campaign_long_sessions and not harvest_due(c, cfg)
            and c.name not in cfg.campaign_keep]
    if len(long) <= cfg.campaign_long_slots:
        return set()
    at_work = {r[0] for r in store.conn.execute(
        "SELECT ref FROM inbox WHERE kind='deep' AND status='taken'")}
    long.sort(key=lambda c: (c.name not in at_work, len(c.marks)))  # ties: the slate's order
    return {c.name for c in long[max(0, cfg.campaign_long_slots):] if c.name not in at_work}


def worked(store, cfg) -> list[Campaign]:
    """The campaigns holding a slot: active and not paused."""
    cs = active(store, cfg)
    off = paused(store, cfg, cs)
    return [c for c in cs if c.name not in off]


def postmortem_path(cfg, name: str) -> Path:
    return Path(cfg.root) / BLUEPRINT_DIR / f"{name}.postmortem.md"


def postmortem(store, cfg, c: Campaign) -> str:
    """What a campaign given up leaves for whoever picks the next one, or
    reopens it: its sessions, the lemmas of its blueprint by status, and the
    notes of its last sessions (where it stuck, what to try next)."""
    rows = store.conn.execute(
        "SELECT taken_at, closed_at, note FROM inbox WHERE kind='deep' AND ref=? "
        "AND taken_at > 0 ORDER BY taken_at", (c.name,)).fetchall()
    day = lambda t: time.strftime("%Y-%m-%d", time.localtime(t)) if t else "?"
    out = [f"# Post-mortem: `{c.name}`", "",
           f"Given up {day(c.last_closed)} after {c.sessions} Codex session(s), "
           f"{max(0.0, c.hours):.0f} h, {day(rows[0][0]) if rows else '?'} to {day(c.last_closed)}; "
           f"the main statement is {c.status or 'not in the knowledge base'}; "
           f"ended because {stalled(c, cfg) or 'it was taken out'}. "
           f"Blueprint: {BLUEPRINT_DIR}/{c.name}.md.", ""]
    if c.lemmas:
        k = c.counts()
        out += ["## Lemmas of the blueprint", "",
                ", ".join(f"{v} {st}" for st, v in sorted(k.items())) + ".", ""]
        proved = [x for x, st in c.lemmas.items() if st == "proved"]
        left = [x for x, st in c.lemmas.items() if st not in ("proved", "rejected")]
        if proved:
            out += ["Proved, for reuse: " + ", ".join(f"`{x}`" for x in proved[:40])
                    + (f" (+{len(proved) - 40})" if len(proved) > 40 else ""), ""]
        if left:
            out += ["Not proved: " + ", ".join(f"`{x}`" for x in left[:40])
                    + (f" (+{len(left) - 40})" if len(left) > 40 else ""), ""]
    out += ["## The last sessions' notes", ""]
    for t0, t1, note in rows[-3:]:
        out += [f"### {day(t0)}", "", (note or "(no note)").strip()[:3000], ""]
    out += ["## Reopening it", "",
            "Only with a route the notes above do not already record as failed: say which "
            "step it changes, and put the campaign back in `codex_campaign` with "
            "`codex_deep_sessions` raised or its sessions reset.", ""]
    return "\n".join(out)


def write_postmortems(store, cfg) -> list[Path]:
    """A post-mortem for each campaign given up that has none yet."""
    out = []
    for c in campaigns(store, cfg):
        p = postmortem_path(cfg, c.name)
        if given_up(c, cfg) and not p.exists():
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(postmortem(store, cfg, c), encoding="utf-8")
            out.append(p)
    return out


def picks(cfg) -> tuple[Path | None, list[dict]]:
    """The goals the latest pick session ranked and stated
    (`state/campaigns/picks-<day>.json`, scripts/codex_campaign_pick.md), best
    first: each a dict with `name` (the statement in the knowledge base) and
    what seeds its blueprint (`title`, `goal`, `literature`, `route`,
    `bottleneck`, `next`)."""
    d = Path(cfg.root) / BLUEPRINT_DIR
    files = sorted(d.glob("picks-*.json")) if d.is_dir() else []
    if not files:
        return None, []
    try:
        rows = json.loads(files[-1].read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return files[-1], []
    rows = [r for r in rows if isinstance(r, dict) and r.get("name")] if isinstance(rows, list) else []
    return files[-1], sorted(rows, key=lambda r: r.get("rank") or 99)


def tried(cfg) -> set[str]:
    """Every statement campaigned on so far: on the slate, or with a post-mortem."""
    d = Path(cfg.root) / BLUEPRINT_DIR
    past = {f.name[:-len(".postmortem.md")] for f in d.glob("*.postmortem.md")} if d.is_dir() else set()
    return past | set(cfg.codex_campaign or [])


# How `last_error` begins on a statement set aside as an open problem (the
# inbox sessions' retire), as opposed to one refuted or refused.
RETIRED = ("Retired", "Out of reach", "Unsolved open", "not handed up")


def goal_blocked(node) -> str:
    """Why a statement cannot be a campaign goal, or ""."""
    if node is None:
        return "not in the knowledge base"
    if node.status == "proved":
        return "already proved"
    if node.status == "rejected" and not (node.last_error or "").startswith(RETIRED):
        return "rejected: " + (node.last_error or "no reason recorded")[:120]
    return ""


def adoptable(store, cfg) -> list[dict]:
    """The goals not campaigned on yet whose statement can be a goal, in the
    order they start: the latest picks only. Each carries `_src`, its file.

    Follow-ups (kb/followup.py) no longer start campaigns (the user,
    2026-12-08: "现在medium我们已经能稳定产出了 主要还是top"): from 12-02 to
    12-06 nine of the slots went to AFTD's own follow-up questions, seven were
    proved, and every one was rated medium, for the reason follow-ups exist:
    each extends a result's method one step ("extending the earlier general
    transition theorem", "a follow-up question of that paper rather than its
    central topic"). The campaigns' hours are for goals picked as top; the
    follow-ups go to the plain deep queue (kb/inbox.py `deep_fill`), whose
    results are the medium ones."""
    done = tried(cfg)
    src, rows = picks(cfg)
    order = [{**r, "_src": src.name if src else "picks"} for r in rows]
    out, seen = [], set()
    for r in order:
        if r["name"] in done or r["name"] in seen or goal_blocked(store.by_name(r["name"])):
            continue
        seen.add(r["name"])
        out.append(r)
    return out


def make_goal(store, cfg, name: str, why: str) -> None:
    """A statement as a campaign goal: stated again if it was set aside as an
    open problem, memory's refusal lifted, the agents' to work on, and marked
    an open problem, so that a session retiring it parks it instead of
    rejecting it (2026-10-30: the EFX goal was rejected that way)."""
    from .memory import Memory
    n = store.by_name(name)
    mem = Memory(cfg, store)
    row = mem.get(n.meta.get("retry_of") or mem.node_fp(n))
    if row is not None:
        mem.unblock(row["fingerprint"], why)
    fields = {"status": "stated", "last_error": ""} if n.status in ("rejected", "stuck") else {}
    store.update(n.id, meta_patch={"open_problem": True, "assigned_prover": "agents",
                                   "parked": False}, **fields)


def seed_blueprint(cfg, pick: dict, source: str = "") -> Path | None:
    """The blueprint a new campaign starts from, out of what the pick session
    wrote about it; None if it has one already."""
    p = blueprint_path(cfg, pick["name"])
    if p.exists():
        return None
    part = lambda key, default: str(pick.get(key) or default).strip()
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text("\n".join([
        f"# {part('title', pick['name'])}", "",
        "## Goal", f"`{pick['name']}` (stated"
        + (f", {pick['problem']}" if pick.get("problem") else "") + "): "
        + part("goal", "see the statement in the knowledge base."), "",
        "## Literature", part("literature", "Not checked yet: search before anything else."), "",
        "## Route", part("route", "None yet."), "",
        "## Bottleneck", "Lean: (name the bottleneck statement here)", "",
        part("bottleneck", "Not identified yet."), "",
        "## Next", part("next", "Session 1: check the literature, compute the smallest open "
                                "cases, choose the route.")
        + (f"\n\nSeeded from {source}; no session has worked this yet." if source else ""), ""]),
        encoding="utf-8")
    return p


def set_slate(cfg, names: list[str], day: str) -> None:
    """`codex_campaign` in the checkout's aftd.config.json (the one before
    kept beside the blueprints), and in `cfg`."""
    cfg.codex_campaign = list(names)
    p = Path(cfg.root) / "aftd.config.json"
    if not p.exists():
        return
    text = p.read_text(encoding="utf-8")
    raw = json.loads(text)
    if raw.get("codex_campaign") == list(names):
        return
    bak = Path(cfg.root) / "state" / f"aftd.config.json.bak-{day.replace('-', '')}-campaign"
    if not bak.exists():
        bak.write_text(text, encoding="utf-8")
    raw["codex_campaign"] = list(names)
    tmp = p.with_suffix(".json.tmp")
    tmp.write_text(json.dumps(raw, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(p)


def adopt(store, cfg, now: float | None = None) -> list[str]:
    """Start the next campaigns by itself (`campaign_autostart`; the user,
    2026-11-18, after a week in which the candidates waited for a choice and
    nothing ran: "自动启动 不要停"): while fewer than `campaign_slots` are
    worked, the best picks not tried yet join `codex_campaign`, each made a
    goal and given a blueprint. Returns the names started."""
    if not getattr(cfg, "campaign_autostart", False):
        return []
    room = cfg.campaign_slots - len(worked(store, cfg))
    if room <= 0:
        return []
    day = time.strftime("%Y-%m-%d", time.localtime(time.time() if now is None else now))
    started = []
    for pick in adoptable(store, cfg)[:room]:
        src = pick.get("_src", "picks")
        make_goal(store, cfg, pick["name"], f"campaign goal from {day} ({src}, rank {pick.get('rank', '?')})")
        seed_blueprint(cfg, pick, f"{BLUEPRINT_DIR}/{src}")
        started.append(pick["name"])
    if started:
        set_slate(cfg, list(cfg.codex_campaign or []) + started, day)
    return started


def pick_due(store, cfg, now: float | None = None) -> str:
    """Why a campaign pick (scripts/campaign_pick.sh) should run now, or "":
    with `campaign_autopick` on, fewer than `campaign_slots` campaigns are
    still worked, no pick waits to be started (`adoptable`), and no pick
    session wrote its candidates in the last `campaign_pick_days`."""
    if not getattr(cfg, "campaign_autopick", False):
        return ""
    n = len(worked(store, cfg))
    if n >= cfg.campaign_slots:
        return ""
    if getattr(cfg, "campaign_autostart", False) and adoptable(store, cfg):
        return ""
    now = time.time() if now is None else now
    d = Path(cfg.root) / BLUEPRINT_DIR
    recent = [f for f in d.glob("candidates-*.md")
              if now - f.stat().st_mtime < cfg.campaign_pick_days * 86400] if d.is_dir() else []
    return "" if recent else (f"{n} of {cfg.campaign_slots} campaign(s) worked: "
                              "choose the next ones")


def report(store, cfg, now: float | None = None) -> str:
    now = time.time() if now is None else now
    cs = campaigns(store, cfg)
    if not cs:
        return "no campaign (`codex_campaign` is empty)"
    lines = []
    off = paused(store, cfg)
    for c in cs:
        state = (f", refuted by {c.refuted_by}" if c.refuted_by
                 else ", given up" if given_up(c, cfg) else ", harvesting" if harvest_due(c, cfg)
                 else ", paused: waits its turn" if c.name in off else "")
        lines.append(f"{c.name}  [{c.status or 'not in the KB'}{state}]")
        lines.append(f"  sessions: {c.sessions} ({c.hours:.0f} h)"
                     + (", bottleneck: " + " ".join(
                         (m or "?") + ("" if src == "lean" else "*")
                         for m, src in list(zip(c.marks, c.mark_sources))[-5:])
                        + (" (* = its own note; the rest Lean's)" if "note" in c.mark_sources[-5:] else "")
                        if c.marks else "")
                     + (f", the last ended {(now - c.last_closed) / 3600:.0f} h ago" if c.last_closed else ""))
        if c.blueprint is None:
            lines.append(f"  blueprint: none yet ({BLUEPRINT_DIR}/{c.name}.md)")
        else:
            k = c.counts()
            route = route_snapshot(store, cfg, c.name)
            bn = bottleneck_snapshot(store, cfg, c.name)
            lines.append(f"  route: {sum(1 for v in route.values() if v != 'proved')} of "
                         f"{len(route)} lemma(s) not proved; bottleneck: "
                         + (", ".join(f"{x} [{v}]" for x, v in bn.items())
                            or "no `Lean:` statement named (its sessions count as unchanged)"))
            lines.append(f"  blueprint: updated {(now - c.blueprint_mtime) / 3600:.0f} h ago; "
                         f"{len(c.lemmas)} lemma(s): "
                         + ", ".join(f"{v} {s}" for s, v in sorted(k.items()))
                         + f"; {c.open_items} waiting in the inbox")
            left = [x for x, s in c.lemmas.items() if s not in ("proved", "rejected")]
            if left:
                lines.append("  not proved: " + ", ".join(left[:12])
                             + (f" (+{len(left) - 12})" if len(left) > 12 else ""))
        if c.last_note:
            lines.append("  last note: " + c.last_note.splitlines()[0][:300])
    return "\n".join(lines)
