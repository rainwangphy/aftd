"""Screening the open problems: breadth before depth (agents/screen.py).

Three stages, each paying for the next:

1. **Screen** (`run`): every open problem of interest at least
   `screen_min_interest`, most important and most recent first, gets one
   cheap session that computes its smallest open cases and hunts for a
   counterexample. The report is kept on the entry (`meta.screen`).
2. **Sprint** (`promote`): a report scoring at least `screen_promote` on a
   central question earns `screen_sprint_sessions` frontier sessions: a deep
   item ahead of the campaigns, carrying what the screen found, to verify it
   (in Lean, against the literature) and take it as far as it goes. A
   problem with no Lean statement yet is handed up to be stated first.
3. **Campaign**: what a sprint moves is for the pick session to rank
   (scripts/codex_campaign_pick.md reads `aftd screen list`).
"""

from __future__ import annotations

import time

from .open_problems import OpenProblems

# Above a campaign's item (kb/inbox.py CAMPAIGN_WORTH = 1e9): a fresh signal
# is tried before a campaign's next session.
SPRINT_WORTH = 2e9


def screened(p) -> dict:
    s = p.meta.get("screen")
    return s if isinstance(s, dict) else {}


def pool(store, cfg, shard: tuple[int, int] = (0, 1)) -> list:
    """The open problems still to screen, best first; `shard` (i, k) keeps
    those with id % k == i, so several processes can share the pool."""
    i, k = shard
    out = [p for p in OpenProblems(store).all(status=["open"])
           if p.interest >= cfg.screen_min_interest and not screened(p) and p.id % k == i]
    out.sort(key=lambda p: (-p.interest, -p.tractability, -p.found_at))
    return out


def screen_one(store, cfg, screener, p, log=lambda m: None) -> dict:
    t0 = time.time()
    try:
        r = screener.screen(p)
    except Exception as e:  # noqa: BLE001 -- one problem's failure is not the pass's
        r = {"ok": False, "reason": f"{type(e).__name__}: {e}"[:300]}
    r["at"] = time.time()
    r["model"] = screener.spec.model
    tries = int(screened(p).get("tries", 0)) + 1
    if not r.get("ok"):
        # Kept, so a problem the agent cannot get through is not tried for ever.
        r.update(signal="failed", score=0, tries=tries)
    OpenProblems(store).update_meta(p.id, screen=r)
    log(f"screen: {p.ref} {r.get('signal')} score {r.get('score')} "
        f"({time.time() - t0:.0f}s) {p.title[:60]}")
    return r


def run(store, cfg, *, limit: int, shard: tuple[int, int] = (0, 1), ids: list[str] | None = None,
        log=lambda m: None) -> list[tuple[str, dict]]:
    from ..agents.screen import Screener
    from ..llm import make_llm
    from ..search.literature import Corpus
    from .memory import Memory

    problems = OpenProblems(store)
    todo = [problems.get(i) for i in ids] if ids else pool(store, cfg, shard)[:limit]
    todo = [p for p in todo if p is not None]
    if not todo:
        return []
    screener = Screener(cfg, cfg.verifier, make_llm(cfg, log=log), store,
                        memory=Memory(cfg, store), corpus=Corpus(cfg.papers_dir), log=log)
    return [(p.ref, screen_one(store, cfg, screener, p, log)) for p in todo]


def hits(store, cfg) -> list:
    """Screened problems worth a sprint, best first."""
    # "formalized": stated since the screen, which is when its sprint starts.
    out = [p for p in OpenProblems(store).all(status=["open", "formalized"])
           if screened(p).get("score", 0) >= cfg.screen_promote and screened(p).get("central")
           and screened(p).get("signal") != "already_solved"]
    out.sort(key=lambda p: (-screened(p)["score"], -p.interest))
    return out


def statement_node(store, p):
    for link in p.links:
        if link.get("role") == "statement":
            n = store.by_name(link.get("node", ""))
            if n is not None:
                return n
    return None


def promote(store, cfg, log=lambda m: None) -> list[str]:
    """Sprint items for the screen's hits (stage 2), each at most
    `screen_sprint_sessions` times; returns the refs handed up."""
    if not cfg.screen_promote:
        return []
    from .campaign import goal_blocked, make_goal
    from .inbox import Inbox

    inbox, added = Inbox(store), []
    for p in hits(store, cfg):
        s = screened(p)
        why = (f"the screen found a signal on {p.ref} ({s.get('signal')}, score {s.get('score')}): "
               f"{str(s.get('summary', ''))[:1500]} Next: {str(s.get('next', ''))[:600]} "
               f"Experiments: {s.get('experiments') or 'see memory'}. A signal is evidence, not "
               f"a result: check the literature that it is still open, reproduce the "
               f"computation, then state and prove in Lean what it shows.")
        n = statement_node(store, p)
        if n is None:
            if inbox.pending("state", p.ref) is None and not s.get("state_asked"):
                inbox.add("state", p.ref, title=p.title[:200], from_agent="screen", urgent=True,
                          priority=SPRINT_WORTH, why="state it for a sprint: " + why)
                OpenProblems(store).update_meta(p.id, screen=dict(s, state_asked=time.time()))
                added.append(p.ref)
            continue
        if goal_blocked(n):
            continue
        # Every sprint item closed counts, taken or not: one the operator
        # returned unworked is a "no" (2026-11-19: IN-1020 came back twice).
        done = store.conn.execute(
            "SELECT count(*) FROM inbox WHERE kind='deep' AND ref=? AND status NOT IN "
            "('open','taken') AND json_extract(meta,'$.sprint')", (n.name,)).fetchone()[0]
        if done >= cfg.screen_sprint_sessions or inbox.pending("deep", n.name) is not None:
            continue
        make_goal(store, cfg, n.name, f"sprint on {p.ref} after the screen's signal")
        inbox.add("deep", n.name, title=n.informal[:200], from_agent="screen",
                  priority=SPRINT_WORTH + s.get("score", 0),
                  meta={"sprint": True, "session": done, "problem": p.ref},
                  why=f"Sprint session {done + 1} of {cfg.screen_sprint_sessions}: " + why)
        added.append(n.name)
        log(f"screen: sprint on {n.name} ({p.ref})")
    return added


def report(store, cfg, *, all_: bool = False) -> str:
    ps = [p for p in OpenProblems(store).all() if screened(p)]
    left = len(pool(store, cfg))
    by: dict[str, int] = {}
    for p in ps:
        by[screened(p).get("signal", "?")] = by.get(screened(p).get("signal", "?"), 0) + 1
    lines = [f"{len(ps)} screened, {left} to go (interest >= {cfg.screen_min_interest}): "
             + ", ".join(f"{v} {k}" for k, v in sorted(by.items(), key=lambda x: -x[1]))]
    ps.sort(key=lambda p: (-screened(p).get("score", 0), p.id))
    for p in ps:
        s = screened(p)
        if not all_ and s.get("score", 0) < 3:
            continue
        lines.append(f"{p.ref} [{s.get('signal')}, {s.get('score')}"
                     f"{', central' if s.get('central') else ''}] {p.title[:70]}")
        lines.append("    " + " ".join(str(s.get("summary", "")).split())[:400])
    return "\n".join(lines)
