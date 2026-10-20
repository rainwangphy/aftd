"""Which statement the Prover takes next: the one that brings the most
valuable goal closest to done.

The queue holds far more than gets proved, and that is by design: most of it
is lemmas the Manager split a hard statement into, spread over dozens of
goals. Taken in the order they came, every goal advances a little and none is
finished -- and a goal counts only once its last lemma is proved. So each
ready statement is scored by the goals it serves (the unproved statements
above it in the dependency graph that nothing unproved needs; itself, if
nothing does):

    score = max over its goals of  value(goal) / (unproved statements the goal still needs)
            / (1 + its own failed attempts)

`value` says what a goal is worth once proved: an open-problem entry's
statement or its negation most, then a partial result whose `advance` says
what it adds, then other partial results and the papers' own results, then
the rest; an entry's goals are weighted by its `interest` (3 is neutral). The
remaining count favours the goals one or two steps from done.

This is the first cut of a rule that will be tuned; it lives here alone so it
can be.
"""

from __future__ import annotations

from .store import Node, Store

OPEN = ("stated", "stuck", "split")  # not yet proved, still in play

VALUE = {"statement": 3.0, "negation": 3.0, "advance": 2.0, "partial": 1.5,
         "paper_result": 1.5, "other": 1.0}


def goal_value(n: Node, links: dict[str, tuple[str, str, str]],
               interest: dict[str, int]) -> float:
    ref, _, role = links.get(n.name, ("", "", ""))
    if role in ("statement", "negation"):
        kind = role
    elif n.meta.get("advance"):
        kind = "advance"
    elif role == "partial":
        kind = "partial"
    elif n.meta.get("paper_result"):
        kind = "paper_result"
    else:
        kind = "other"
    weight = interest.get(ref, 3) / 3 if ref else 1.0
    return VALUE[kind] * weight


def rank(store: Store, nodes: list[Node]) -> list[Node]:
    """`nodes` (ready to prove), most worth proving first."""
    if not nodes:
        return []
    from .open_problems import OpenProblems
    from .research import problem_links

    problems = OpenProblems(store)
    links = problem_links(problems)
    interest = {p.ref: p.interest for p in problems.all()}
    status = dict(store.conn.execute("SELECT id, status FROM nodes"))
    unproved = {i for i, s in status.items() if s in OPEN}
    up: dict[str, list[str]] = {}
    down: dict[str, list[str]] = {}
    for src, dst in store.conn.execute("SELECT src, dst FROM edges"):
        if src in unproved and dst in unproved:
            up.setdefault(src, []).append(dst)
            down.setdefault(dst, []).append(src)

    goals_memo: dict[str, set[str]] = {}

    def goals(nid: str) -> set[str]:
        if nid in goals_memo:
            return goals_memo[nid]
        goals_memo[nid] = set()  # a cycle, should one exist, ends here
        above = up.get(nid, [])
        out = set().union(*(goals(d) for d in above)) if above else {nid}
        goals_memo[nid] = out
        return out

    remaining_memo: dict[str, int] = {}

    def remaining(gid: str) -> int:
        if gid not in remaining_memo:
            seen, stack = {gid}, [gid]
            while stack:
                for s in down.get(stack.pop(), []):
                    if s not in seen:
                        seen.add(s)
                        stack.append(s)
            remaining_memo[gid] = len(seen)
        return remaining_memo[gid]

    by_id: dict[str, Node] = {}

    def node(gid: str) -> Node | None:
        if gid not in by_id:
            n = store.get(gid)
            if n is not None:
                by_id[gid] = n
        return by_id.get(gid)

    def score(n: Node) -> float:
        best = 0.0
        for g in goals(n.id):
            gn = n if g == n.id else node(g)
            if gn is not None:
                best = max(best, goal_value(gn, links, interest) / remaining(g))
        return best / (1 + n.attempts)

    scored = {n.id: score(n) for n in nodes}
    return sorted(nodes, key=lambda n: (-scored[n.id], n.created_at))
