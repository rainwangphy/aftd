"""Repair the knowledge base's dependency edges from what Lean says each
module uses (rows from scripts/lean_dep_graph.py's dump, run with root AFTD).

For each proved node, the edges Lean supports are the KB modules its module's
constants use. An edge to a definition, structure or class that Lean does not
support came from the old text scan (a bound variable `F`, a `p.support`) and
is removed, unless the commands in front of the declaration name it (an
unused `variable [C U] in` is not in the term but must elaborate). Theorems
and instances keep their edges whatever the dump says: a
simp lemma closed by rfl and a coercion instance can be needed and leave no
trace. A node that loses an edge also gains the edges Lean says it needs, so
its imports never relied on the removed one. Nodes that lose nothing are left
alone.

The dump, run in the Lean project (lean/), takes a few minutes:

    python3 -c "import sys; sys.path.insert(0, 'scripts'); from pathlib import Path; \
      import lean_dep_graph as g; g.dump(Path('lean'), 'AFTD', Path('state/aftd_rows.jsonl').resolve())"

    python3 scripts/fix_edges.py ROWS KB [--only a,b] [--apply --lean-dir DIR] [--report FILE]

Without --apply nothing is written. With it, the edges change in KB and the
changed nodes' modules are rewritten under DIR; then `lake build` decides.
Back up KB first.
"""

from __future__ import annotations

import argparse
import json
import sys
import types
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config  # noqa: E402
from aftd.kb import KnowledgeBase  # noqa: E402
from aftd.kb.knowledge_base import _GENERATED, _IDENT, context_prefix, opened_namespaces, shared_aux  # noqa: E402
from aftd.kb.store import Store  # noqa: E402
from aftd.lean.source import module_of  # noqa: E402



def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("rows")
    ap.add_argument("kb")
    ap.add_argument("--only", default="")
    ap.add_argument("--apply", action="store_true")
    ap.add_argument("--lean-dir")
    ap.add_argument("--report")
    a = ap.parse_args()

    used: dict[str, set[str]] = {}       # module -> KB modules its constants use
    used_names: dict[str, set[str]] = {}  # module -> KB-module constants it uses
    for line in open(a.rows):
        r = json.loads(line)
        if "module_imports" in r:
            continue
        m = r["module"]
        if not m.startswith("AFTD.Kb."):
            continue
        s = used.setdefault(m, set())
        t = used_names.setdefault(m, set())
        for d in r["deps"]:
            if d["module"].startswith("AFTD.Kb.") and d["module"] != m:
                s.add(d["module"])
                t.add(d["name"])
            elif d["module"] == m or not d["module"]:
                t.add(d["name"])

    store = Store(a.kb)
    kb = KnowledgeBase(Config(), store, types.SimpleNamespace())
    proved = store.nodes(status="proved")
    mod = {n.id: module_of(n.name, store.topic_domain(n.topic)) for n in proved}
    by_mod = {m: i for i, m in mod.items()}
    byid = {n.id: n for n in proved}
    only = {x for x in a.only.split(",") if x}
    by_name = {n.name: n for n in proved}

    def owner_of(c: str) -> str | None:
        if shared_aux(c):
            return None
        if c in by_name:
            return by_name[c].id
        parts = c.split(".")
        for k in range(len(parts) - 1, 0, -1):
            o = by_name.get(".".join(parts[:k]))
            if o is not None:
                ok = o.kind in ("structure", "class", "inductive") or _GENERATED.fullmatch(parts[k])
                return o.id if ok else None
        return None

    plan, missing, removed_names = [], [], Counter()
    for n in proved:
        if only and n.name not in only:
            continue
        m = mod[n.id]
        if m not in used:
            missing.append(n.name)
            continue
        cur = {r[0]: r[1] for r in store.conn.execute(
            "SELECT src, kind FROM edges WHERE dst=?", (n.id,))}
        lean = {by_mod[x] for x in used[m] if x in by_mod}
        # An equation lemma is realized in the first module that needs it, and
        # the dump files it there: `payment.eq_1` used here may be listed under
        # some other module. By name it belongs to `payment`.
        for c in used_names[m]:
            o = owner_of(c)
            if o is not None and o != n.id:
                lean.add(o)
                # Theorems and instances can be needed and leave no trace in the
        # term: a simp lemma closed by rfl, a coercion unfolded away. Only
        # edges to what Lean would see if it were used are judged.
        keep = {i for i, k in cur.items() if k == "dep" and i in byid
                and byid[i].kind in ("theorem", "lemma", "instance")}
        want = lean | keep
        remove = {i for i, k in cur.items() if k == "dep" and i not in want}
        # What stands in front of the declaration (an import's `variable
        # [TotalPreorder U] in`, its notation) elaborates too, and an unused
        # variable leaves the term.
        if remove:
            # A dotted name written out whole is no bound variable, and
            # `unfold` or `simp only [...]` can need it and leave no trace.
            for ident in set(_IDENT.findall(n.source())):
                if "." in ident:
                    o = owner_of(ident)
                    if o is not None and o != n.id:
                        want.add(o)
            prefix = context_prefix(n)
            want |= set(kb._prefix_used(n)) & set(cur)
            # `open VNM in` needs a module that declares `VNM`.
            spaces = tuple(f"{ns}." for ns in opened_namespaces(prefix))
            if spaces:
                want |= {i for i in cur if i in byid and byid[i].name.startswith(spaces)}
            remove = {i for i in remove if i not in want}
        if not remove:
            continue
        add = want - set(cur)
        plan.append((n, remove, add))
        for i in remove:
            removed_names[byid[i].name if i in byid else i] += 1

    print(f"proved nodes {len(proved)}; modules in the dump {len(used)}; "
          f"nodes not in the dump {len(missing)}")
    print(f"nodes to change {len(plan)}; edges removed {sum(len(r) for _, r, _ in plan)}; "
          f"edges added {sum(len(x) for _, _, x in plan)}")
    print("most removed:", removed_names.most_common(25))
    for n, rem, add in plan[:15]:
        print(f"  {n.name}: -{sorted(byid[i].name for i in rem if i in byid)} "
              f"+{sorted(byid[i].name for i in add if i in byid)}")
    if a.report:
        Path(a.report).write_text(json.dumps([
            {"name": n.name, "module": mod[n.id],
             "remove": sorted(byid[i].name for i in rem if i in byid),
             "add": sorted(byid[i].name for i in add if i in byid)}
            for n, rem, add in plan], indent=1))
    if missing:
        print("not in the dump (left alone):", missing[:10])

    if not a.apply:
        return 0
    from aftd.lean.env import LeanEnv
    cfg = Config()
    cfg.lean_dir = Path(a.lean_dir)
    env = LeanEnv(cfg, committed_log=lambda: [], domain_of=store.domain_of_node)
    # Every wrong edge goes first: one still standing elsewhere can close a
    # cycle with an edge Lean asks for here.
    with store.tx() as c:
        for n, rem, _ in plan:
            for i in rem:
                c.execute("DELETE FROM edges WHERE src=? AND dst=? AND kind='dep'", (i, n.id))
    refused = []
    for n, _, add in plan:
        for i in add:
            try:
                store.add_edge(i, n.id)
            except ValueError as e:
                refused.append((n.name, byid[i].name if i in byid else i, str(e)))
    for n, _, _ in plan:
        env.write_node_file(n, [d.name for d in store.direct_deps(n.id)])
    for r in refused:
        print("refused (cycle):", *r)
    print(f"applied: {len(plan)} modules rewritten under {a.lean_dir}")
    print("modules:", " ".join(mod[n.id] for n, _, _ in plan[:50]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
