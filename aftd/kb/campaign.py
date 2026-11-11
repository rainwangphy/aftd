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
    harvested: bool = False          # its harvest session has ended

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
        rows = store.conn.execute(
            "SELECT taken_at, closed_at, note, json_extract(meta,'$.harvest') FROM inbox "
            "WHERE kind='deep' AND ref=? AND taken_at > 0 ORDER BY taken_at", (name,)).fetchall()
        c.harvested = any(h and cl for _, cl, _, h in rows)
        rows = [r[:3] for r in rows if not r[3]]
        c.sessions = len(rows)
        c.hours = sum(((cl or time.time()) - t) for t, cl, _ in rows) / 3600
        done = [r for r in rows if r[1]]
        c.marks = [bottleneck_mark(r[2]) for r in done]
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
    2026-11-11 must not revive campaigns already harvested."""
    if c.status in ("proved", "rejected"):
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
    """The campaigns still worked: in the KB, not settled, not given up."""
    return [c for c in campaigns(store, cfg)
            if c.status and c.status not in ("proved", "rejected") and not given_up(c, cfg)]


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


def pick_due(store, cfg, now: float | None = None) -> str:
    """Why a campaign pick (scripts/campaign_pick.sh) should run now, or "":
    with `campaign_autopick` on, no campaign is still worked and no
    candidates file was written in the last `campaign_pick_days`."""
    if not getattr(cfg, "campaign_autopick", False) or active(store, cfg):
        return ""
    now = time.time() if now is None else now
    d = Path(cfg.root) / BLUEPRINT_DIR
    recent = [f for f in d.glob("candidates-*.md")
              if now - f.stat().st_mtime < cfg.campaign_pick_days * 86400] if d.is_dir() else []
    return "" if recent else "no campaign is worked: choose the next ones"


def report(store, cfg, now: float | None = None) -> str:
    now = time.time() if now is None else now
    cs = campaigns(store, cfg)
    if not cs:
        return "no campaign (`codex_campaign` is empty)"
    lines = []
    for c in cs:
        state = ", given up" if given_up(c, cfg) else ", harvesting" if harvest_due(c, cfg) else ""
        lines.append(f"{c.name}  [{c.status or 'not in the KB'}{state}]")
        lines.append(f"  sessions: {c.sessions} ({c.hours:.0f} h)"
                     + (f", bottleneck: {' '.join(m or '?' for m in c.marks[-5:])}" if c.marks else "")
                     + (f", the last ended {(now - c.last_closed) / 3600:.0f} h ago" if c.last_closed else ""))
        if c.blueprint is None:
            lines.append(f"  blueprint: none yet ({BLUEPRINT_DIR}/{c.name}.md)")
        else:
            k = c.counts()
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
