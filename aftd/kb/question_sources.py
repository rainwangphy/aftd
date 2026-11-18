"""Two places good questions come from that the proposing lane did not look
(scripts/codex_propose.md; the idea from exactory.ai's open conjecturer
prompt, read 2026-11-19, which lists an agent's own stalled attacks and the
gaps recent results leave among its sources of problems):

- **stalled attacks** (`stalled`): the step each campaign and deep session
  gave up at. Nine campaigns ended at a named bottleneck that was recorded
  in a blueprint and then left; the weakest hypothesis under which that step
  goes through, or the obstruction itself made exact, is a question with a
  pedigree and a foothold.
- **fresh breakthroughs** (`settled`): the listed open problems a paper has
  just settled, and the ones settled here. The construction or method that
  did it stops somewhere, and the next question is new, wanted and little
  worked on.

`aftd candidates sources` prints both for a proposing session.
"""

from __future__ import annotations

import re
import time
from pathlib import Path

from .campaign import BLUEPRINT_DIR


def _section(text: str, title: str, limit: int) -> str:
    m = re.search(rf"^## {re.escape(title)}\s*\n(.*?)(?=^## |\Z)", text, re.S | re.M)
    return " ".join(m.group(1).split())[:limit] if m else ""


def stalled(store, cfg, limit: int = 12) -> list[dict]:
    """Unsettled statements with a blueprint or at least two closed deep
    sessions, the latest worked first: where each one stuck."""
    rows = store.conn.execute(
        "SELECT ref, count(*), max(closed_at) FROM inbox WHERE kind='deep' AND taken_at > 0 "
        "AND closed_at > 0 GROUP BY ref ORDER BY max(closed_at) DESC").fetchall()
    out = []
    for ref, k, last in rows:
        n = store.by_name(ref)
        p = Path(cfg.root) / BLUEPRINT_DIR / f"{ref}.md"
        if n is None or n.status == "proved" or (k < 2 and not p.exists()):
            continue
        note = store.conn.execute(
            "SELECT note FROM inbox WHERE kind='deep' AND ref=? AND closed_at > 0 "
            "ORDER BY closed_at DESC LIMIT 1", (ref,)).fetchone()[0] or ""
        text = p.read_text(errors="replace") if p.exists() else ""
        out.append({
            "name": ref, "sessions": k, "last": last, "informal": n.informal[:300],
            "problem": f"OP-{n.meta['open_problem_id']}" if n.meta.get("open_problem_id") else "",
            "bottleneck": _section(text, "Bottleneck", 700),
            "blueprint": str(p.relative_to(cfg.root)) if text else "",
            "note": " ".join(note.split())[:500]})
        if len(out) >= limit:
            break
    return out


def settled(store, cfg, days: float = 45.0, limit: int = 15, now: float | None = None) -> list[dict]:
    """Listed open problems settled in the last `days`: by a paper
    (`reported_solved`, with what the paper says) or in the knowledge base."""
    now = time.time() if now is None else now
    out = []
    for r in store.conn.execute(
            "SELECT id, title, source, status_note, updated_at FROM open_problems "
            "WHERE status='reported_solved' AND updated_at > ? ORDER BY updated_at DESC",
            (now - days * 86400,)):
        out.append({"problem": f"OP-{r[0]}", "title": r[1], "source": r[2], "by": "a paper",
                    "how": " ".join((r[3] or "").split())[:500], "at": r[4]})
    for r in store.conn.execute(
            "SELECT name, informal, json_extract(meta,'$.open_problem_id'), "
            "json_extract(meta,'$.open_problem_role'), updated_at FROM nodes "
            "WHERE status='proved' AND depth=0 AND updated_at > ? "
            "AND json_extract(meta,'$.open_problem_role') IN ('statement','negation') "
            "ORDER BY updated_at DESC", (now - days * 86400,)):
        out.append({"problem": f"OP-{r[2]}" if r[2] else "", "title": (r[1] or "")[:200],
                    "source": f"`{r[0]}`", "by": f"the knowledge base ({r[3]})",
                    "how": "", "at": r[4]})
    out.sort(key=lambda d: -d["at"])
    return out[:limit]


def text(store, cfg) -> str:
    day = lambda t: time.strftime("%Y-%m-%d", time.localtime(t))
    lines = ["## Stalled attacks: where each one stuck (pattern `stalled_step`)", ""]
    for s in stalled(store, cfg):
        lines.append(f"- `{s['name']}`" + (f" ({s['problem']})" if s["problem"] else "")
                     + f", {s['sessions']} session(s), last {day(s['last'])}: {s['informal']}")
        if s["bottleneck"]:
            lines.append(f"    bottleneck: {s['bottleneck']}")
        elif s["note"]:
            lines.append(f"    last note: {s['note']}")
        if s["blueprint"]:
            lines.append(f"    blueprint: {s['blueprint']}")
    lines += ["", "## Just settled: what does each leave open? (pattern `after_breakthrough`)", ""]
    for s in settled(store, cfg):
        lines.append(f"- {s['problem']} {s['title']} -- settled by {s['by']}, {day(s['at'])}"
                     + (f"; {s['source']}" if s["source"] else ""))
        if s["how"]:
            lines.append(f"    {s['how']}")
    return "\n".join(lines)
