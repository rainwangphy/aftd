"""Research compounding: a result's method turned into the next questions
(the RSI loop L1; the user, 2026-12-02: "我觉得这个RSI的感觉还不够").

Each research-level result rated top (and, a few a day, medium) gets one
Codex session (scripts/followup.sh, scripts/codex_followup.md) that

- writes the method as a technique note, state/techniques/<slug>.md: the
  idea that carried the proof, the Lean declarations that hold it, and where
  else it should work -- the notes every later session reads first
  (state/techniques/INDEX.md, `aftd followup index`);
- states the follow-up questions the method opens (generalizations, the
  same method on neighbouring problems) in the knowledge base, ranked, in
  state/campaigns/followups-<slug>.json, the format of the pick session's
  picks, which Codex's deep queue takes by itself (kb/inbox.py `deep_fill`,
  a top result's first; since 2026-12-08 not the campaigns, whose slots are
  for goals picked as top: kb/campaign.py `adoptable`).

A result is tried at most `followup_tries` times; `followup_per_day`
sessions a day at most, a top result first, then the newest medium one no
older than `followup_medium_days`.
"""

from __future__ import annotations

import json
import time
from pathlib import Path

TECH_DIR = "state/techniques"
STATE = "state/followups.json"
TIERS = ("top", "medium")


def blog_dir(cfg) -> Path:
    return Path(cfg.root) / "platform" / "web" / "blog"


def results(cfg) -> list[dict]:
    """The published posts rated top or medium, newest first: slug, tier,
    date, title, problem."""
    d = blog_dir(cfg)
    out = []
    for f in sorted(d.glob("*.json"), reverse=True) if d.is_dir() else []:
        try:
            p = json.loads(f.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        if p.get("tier") in TIERS:
            out.append({"slug": p.get("slug") or f.stem, "tier": p["tier"],
                        "date": p.get("date", ""), "title": p.get("title", ""),
                        "problem": (p.get("problem") or {}).get("ref", "")})
    return out


def _state(cfg) -> dict:
    try:
        return json.loads((Path(cfg.root) / STATE).read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def _save(cfg, st: dict) -> None:
    p = Path(cfg.root) / STATE
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(".tmp")
    tmp.write_text(json.dumps(st, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    tmp.replace(p)


def note_path(cfg, slug: str) -> Path:
    return Path(cfg.root) / TECH_DIR / f"{slug}.md"


def done(cfg, slug: str) -> bool:
    """Its technique note is written (the session's first duty)."""
    return note_path(cfg, slug).is_file()


def next_due(cfg, now: float | None = None) -> dict | None:
    """The result whose follow-up session should run now, or None."""
    if getattr(cfg, "followup_per_day", 0) <= 0:
        return None
    now = time.time() if now is None else now
    day = time.strftime("%Y-%m-%d", time.localtime(now))
    st = _state(cfg)
    if sum(1 for r in st.values() if day in r.get("days", [])) >= cfg.followup_per_day:
        return None
    cutoff = time.strftime("%Y-%m-%d", time.localtime(now - cfg.followup_medium_days * 86400))
    rows = [r for r in results(cfg)
            if not done(cfg, r["slug"])
            and len(st.get(r["slug"], {}).get("days", [])) < cfg.followup_tries
            and (r["tier"] == "top" or r["date"] >= cutoff)]
    tops = [r for r in rows if r["tier"] == "top"]
    meds = sorted((r for r in rows if r["tier"] == "medium"), key=lambda r: r["date"], reverse=True)
    return (tops or meds or [None])[0]


def mark_started(cfg, slug: str, now: float | None = None) -> None:
    now = time.time() if now is None else now
    st = _state(cfg)
    r = st.setdefault(slug, {"days": []})
    r["days"].append(time.strftime("%Y-%m-%d", time.localtime(now)))
    _save(cfg, st)


def followup_picks(cfg) -> list[dict]:
    """Every follow-up goal the sessions stated, each with `from_tier` and
    `_src` (its file): those of top results first, best rank first."""
    d = Path(cfg.root) / "state" / "campaigns"
    tier = {r["slug"]: r["tier"] for r in results(cfg)}
    out = []
    for f in sorted(d.glob("followups-*.json")) if d.is_dir() else []:
        slug = f.stem[len("followups-"):]
        try:
            rows = json.loads(f.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        for r in rows if isinstance(rows, list) else []:
            if isinstance(r, dict) and r.get("name"):
                out.append({**r, "from_tier": tier.get(slug, "medium"), "_src": f.name})
    out.sort(key=lambda r: (r["from_tier"] != "top", r.get("rank") or 99))
    return out


def write_index(cfg) -> Path:
    """state/techniques/INDEX.md: one line per technique note, newest first."""
    d = Path(cfg.root) / TECH_DIR
    d.mkdir(parents=True, exist_ok=True)
    lines = ["# Techniques behind AFTD's own results",
             "",
             "Each note is the method of one research-level result, with the Lean",
             "declarations that hold it and where else it should work. Before choosing",
             "a route, read the notes whose topic is near yours: a route that reuses",
             "one is preferred, and says which.", ""]
    for f in sorted(d.glob("*.md"), reverse=True):
        if f.name == "INDEX.md":
            continue
        head = ""
        for ln in f.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                head = ln.lstrip("# ").strip()
                break
        lines.append(f"- `{f.name}`: {head}")
    p = d / "INDEX.md"
    p.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return p
