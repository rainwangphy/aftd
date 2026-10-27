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
            "SELECT taken_at, closed_at, note FROM inbox WHERE kind='deep' AND ref=? "
            "AND taken_at > 0 ORDER BY taken_at", (name,)).fetchall()
        c.sessions = len(rows)
        c.hours = sum(((cl or time.time()) - t) for t, cl, _ in rows) / 3600
        done = [r for r in rows if r[1]]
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


def report(store, cfg, now: float | None = None) -> str:
    now = time.time() if now is None else now
    cs = campaigns(store, cfg)
    if not cs:
        return "no campaign (`codex_campaign` is empty)"
    lines = []
    for c in cs:
        lines.append(f"{c.name}  [{c.status or 'not in the KB'}]")
        lines.append(f"  sessions: {c.sessions} ({c.hours:.0f} h)"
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
