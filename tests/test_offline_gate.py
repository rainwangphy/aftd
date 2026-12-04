"""A proof the REPL accepts but `lake build` rejects is not proved.

Run with `python3 tests/test_offline_gate.py` (no Lean: the environment is a
stub whose offline build fails or succeeds on demand).
"""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase
from aftd.lean import CheckResult
from aftd.kb import Store

FAILS = 0


def check(label: str, cond: bool) -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label)
    if not cond:
        FAILS += 1


class StubEnv:
    def __init__(self, root):
        self.root = root
        self.build_ok = True
        self.files: set[str] = set()

    def node_module(self, name):
        return f"AFTD.Kb.{name}"

    def write_node_file(self, node, deps):
        self.files.add(node.name)

    def remove_node_file(self, name):
        self.files.discard(name)

    def regenerate_root(self, names):
        pass

    def lake_build_batched(self, target, timeout=None):
        return self.lake_build([target], timeout)

    def lake_build(self, targets, timeout=None):
        if self.build_ok:
            return True, "Build completed successfully."
        return False, "error: x.lean:3:6: Tactic `rewrite` failed\nerror: build failed"


def main() -> int:
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    env = StubEnv(store.path.parent)
    kb = KnowledgeBase(Config(), store, env)
    verified = CheckResult(ok=True, verified=True, axioms={"t": ["propext"]})

    def add(name):
        return store.add_node(
            name=name, kind="theorem", topic="t",
            statement=f"theorem {name} : True", status="proving",
        )

    env.build_ok = False
    a = add("repl_only")
    check("accept_proof refuses what lake build rejects",
          kb.accept_proof(a, ":= trivial", check=verified) is False)
    fresh = store.get(a.id)
    check("the node is not proved", fresh.status == "proving")
    check("its proof is not kept", fresh.proof == "")
    check("the build error is the node's last error", "rewrite" in fresh.last_error)
    check("the reason is handed to the prover", "OFFLINE BUILD REJECTED" in kb.last_rejection)
    check("its module is removed", "repl_only" not in env.files)

    env.build_ok = True
    b = add("builds_offline")
    check("accept_proof takes what lake build accepts",
          kb.accept_proof(b, ":= trivial", check=verified) is True)
    check("that node is proved", store.get(b.id).status == "proved")
    check("its module stays", "builds_offline" in env.files)

    # A decomposition leaves an edge to a lemma it asked for; a proof found
    # without it must not import that lemma's module, which is not built.
    written: dict[str, list[str]] = {}
    real_write = env.write_node_file
    env.write_node_file = lambda node, deps: (written.__setitem__(node.name, list(deps)),
                                              real_write(node, deps))
    lemma = add("asked_for_lemma")
    whole = add("proved_without_lemma")
    store.add_edge(lemma.id, whole.id)
    store.add_edge(b.id, whole.id)
    check("a proof that skips an unproved lemma is accepted",
          kb.accept_proof(whole, ":= trivial", check=verified) is True)
    check("its module imports the proved dependency, not the unproved one",
          written.get("proved_without_lemma") == ["builds_offline"])
    env.write_node_file = real_write

    # While `lake build` runs, the store must not call the node proved: anyone
    # reading it then (a publish, another session) would take an unchecked proof.
    seen: list[str] = []
    env.build_ok = True
    d = add("mid_build")
    real_build = env.lake_build

    def watching_build(targets, timeout=None):
        seen.append(store.get(d.id).status)
        return real_build(targets, timeout)

    env.lake_build = watching_build
    kb.accept_proof(d, ":= trivial", check=verified)
    env.lake_build = real_build
    check("the node is not proved while its build runs", seen == ["proving"])

    # A build that raises is a failed build, not a pass.
    def raising_build(targets, timeout=None):
        raise OSError("lake: not found")

    env.lake_build = raising_build
    e = add("build_raises")
    check("accept_proof refuses when the build raises",
          kb.accept_proof(e, ":= trivial", check=verified) is False)
    check("that node is not proved", store.get(e.id).status != "proved")
    check("its proof is not kept", store.get(e.id).proof == "")
    check("its module is removed", "build_raises" not in env.files)
    env.lake_build = real_build

    # Cleanup that raises after a rejection (2026-10-06: `.DS_Store` in the Kb
    # directory) must not leave the node proved.
    env.build_ok = False
    real_remove = env.remove_node_file

    def raising_remove(name):
        raise NotADirectoryError(f"Kb/.DS_Store/{name}.lean")

    env.remove_node_file = raising_remove
    f = add("cleanup_raises")
    check("accept_proof refuses when cleanup raises",
          kb.accept_proof(f, ":= trivial", check=verified) is False)
    check("that node is not proved", store.get(f.id).status != "proved")
    env.remove_node_file = real_remove

    # A definition added with `add` is proved only after its module builds.
    seen.clear()

    def watching_def_build(targets, timeout=None):
        seen.append(store.by_name("def_mid_build").status)
        return real_build(targets, timeout)

    env.lake_build = watching_def_build
    env.build_ok = True
    kb.env.elaborate = lambda *a, **k: CheckResult(ok=True, verified=True, axioms={})
    kb.env.name_is_free = lambda name: True
    r = kb.add_declaration(name="def_mid_build", kind="def", topic="t",
               statement="def def_mid_build : Nat", body=":= 1")
    check("a definition is not proved while its build runs",
          bool(seen) and seen[0] != "proved")
    check("and is proved once it builds",
          r.ok and store.by_name("def_mid_build").status == "proved")
    env.build_ok = False
    seen.clear()
    r = kb.add_declaration(name="def_bad_build", kind="def", topic="t",
               statement="def def_bad_build : Nat", body=":= 2")
    check("a definition whose build fails is rejected",
          not r.ok and store.by_name("def_bad_build").status == "rejected")
    env.lake_build = real_build

    cfg = Config()
    cfg.offline_gate = False
    env.build_ok = False
    kb2 = KnowledgeBase(cfg, store, env)
    c = add("gate_off")
    check("with the gate off the REPL verdict stands",
          kb2.accept_proof(c, ":= trivial", check=verified) is True)

    batches()

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


class BatchEnv(StubEnv):
    """`lake build` of several modules: those named in `bad` fail, and so does
    whatever imports them; Lean writes an `.olean` only for what built."""

    def __init__(self, store):
        super().__init__(store.path.parent)
        self.store = store
        self.bad: set[str] = set()
        self.oleans: set[str] = set()
        self.calls: list[list[str]] = []
        self.stop = False  # like lake: nothing after the first failure is built
        self.warn: set[str] = set()  # build, with a warning naming them

    def clear_build(self, module):
        self.oleans.discard(module)

    def built(self, module):
        return module in self.oleans

    def lake_build(self, targets, timeout=None):
        self.calls.append(list(targets))
        ok, named = True, []
        for m in targets:
            name = m.removeprefix("AFTD.Kb.")
            node = self.store.by_name(name)
            deps = {d.name for d in self.store.direct_deps(node.id)} if node else set()
            if self.stop and not ok:
                continue
            if name in self.bad or any(f"AFTD.Kb.{d}" not in self.oleans for d in deps if d in self.files):
                if name in self.bad:
                    named.append(f"error: AFTD/Kb/{name}.lean:3:6: unknown identifier")
                ok = False
            else:
                self.oleans.add(m)
                if name in self.warn:
                    named.append(f"warning: AFTD/Kb/{name}.lean:3:6: unused variable")
        return ok, "Build completed successfully." if ok else "\n".join(named)


def batches() -> None:
    print("batches")
    store = Store(Path(tempfile.mkdtemp()) / "kb.sqlite3")
    env = BatchEnv(store)
    kb = KnowledgeBase(Config(), store, env)
    verified = CheckResult(ok=True, verified=True, axioms={"t": ["propext"]})

    def add(name, deps=()):
        n = store.add_node(name=name, kind="theorem", topic="t",
                           statement=f"theorem {name} : True", status="stated")
        for d in deps:
            store.add_edge(store.by_name(d).id, n.id)
        return n

    kb.defer_offline()
    a, b = add("ba"), add("bb", ["ba"])
    check("a queued proof is accepted", kb.accept_proof(a, ":= trivial", check=verified))
    kb.accept_proof(b, ":= trivial", check=verified)
    check("nothing is built yet", env.calls == [])
    check("a queued node is not proved, and out of the provers' queue",
          store.get(a.id).status == "proposed" and store.get(a.id).proof == "")
    check("the REPL replays queued nodes, in order, after the proved ones",
          [i for i, _ in kb.committed_log()][-2:] == [a.id, b.id])
    res = kb.flush_offline()
    check("one `lake build` for the batch", env.calls == [["AFTD.Kb.ba", "AFTD.Kb.bb"]])
    check("each built node is proved, with its proof",
          all(why is None for _, why in res)
          and all(store.get(n.id).status == "proved" and store.get(n.id).proof for n in (a, b)))
    check("the queue is empty", kb.n_queued == 0)

    env.calls.clear()
    c, d, e = add("bc"), add("bd", ["bc"]), add("be")
    for n in (c, d, e):
        kb.accept_proof(n, ":= trivial", check=verified)
    env.bad = {"bc"}
    res = dict((n.name, why) for n, why in kb.flush_offline())
    check("what built is proved", store.get(e.id).status == "proved" and res["be"] is None)
    check("the second build asks only for what built", env.calls[1] == ["AFTD.Kb.be"])
    check("what failed is not proved, and back as it was",
          store.get(c.id).status == "stated" and store.get(c.id).proof == "")
    check("its build error is its failure", "unknown identifier" in (res["bc"] or ""))
    check("what imports it fails with it", res["bd"] is not None and store.get(d.id).status == "stated")
    check("their modules are removed", not {"bc", "bd"} & env.files and "be" in env.files)

    env.calls.clear()
    env.stop = True
    g, h, i = add("bg"), add("bh", ["bg"]), add("bi")
    for n in (g, h, i):
        kb.accept_proof(n, ":= trivial", check=verified)
    env.bad = {"bg"}
    res = dict((n.name, why) for n, why in kb.flush_offline())
    check("what lake never reached after a failure is asked again and proved",
          res["bi"] is None and store.get(i.id).status == "proved")
    check("... without the module that failed and what imports it",
          env.calls[1] == ["AFTD.Kb.bi"] and res["bg"] is not None and res["bh"] is not None)

    # Lake names one failure a round; past four rounds, still no module is
    # built alone, and one only warned about is not taken for a failure.
    env.calls.clear()
    many = [add(f"bx{k}") for k in range(7)]
    for n in many:
        kb.accept_proof(n, ":= trivial", check=verified)
    env.bad = {f"bx{k}" for k in range(6)}
    env.warn = {"bx6"}
    res = dict((n.name, why) for n, why in kb.flush_offline())
    check("each round drops the failure lake named, until the rest builds",
          res["bx6"] is None and store.get(many[6].id).status == "proved"
          and all(res[f"bx{k}"] for k in range(6)))
    check("... and never one module at a time",
          len(env.calls) == 7 and all(len(c) > 1 or c == ["AFTD.Kb.bx6"] for c in env.calls))
    env.stop = False
    env.warn = set()

    env.bad = set()
    f = add("bf")
    kb.accept_proof(f, ":= trivial", check=verified)
    gone = kb.abandon_offline("stopped")
    check("an abandoned batch builds nothing and proves nothing",
          [n.name for n, _ in gone] == ["bf"] and store.get(f.id).status == "stated"
          and "bf" not in env.files)

    # An imported definition whose batch build fails leaves no trace.
    kb.env.elaborate = lambda *a, **k: CheckResult(ok=True, verified=True, axioms={})
    kb.env.name_is_free = lambda name: True
    r = kb.add_declaration(name="bdef", kind="def", topic="t", statement="def bdef : Nat",
                           body=":= 1", meta={"lean_from": {"repo": "x"}, "provenance": "literature",
                                               "source": "x"})
    check("a definition waits for its batch", r.ok and kb.queued(r.node.id)
          and store.by_name("bdef").status == "proposed")
    env.bad = {"bdef"}
    kb.flush_offline()
    check("an imported definition that does not build is gone", store.by_name("bdef") is None)

    # A failed import that something else in the batch depends on: removing it
    # first would leave a dependent behind (`remove_node` refuses), so the
    # dependents are settled first, and the caller sees them first.
    imp = {"lean_from": {"repo": "x"}, "provenance": "literature", "source": "x"}
    env.bad = set()
    chain = (("bd1", ()), ("bd2", ("bd1",)), ("bd3", ("bd2",)), ("bok", ()))
    for i, (name, deps) in enumerate(chain, 2):
        # Distinct values: the same statement twice is refused as a duplicate.
        r = kb.add_declaration(name=name, kind="def", topic="t", statement=f"def {name} : Nat",
                               body=f":= {i}", depends_on=deps, meta=dict(imp))
        check(f"{name} waits for its batch", r.ok and kb.queued(r.node.id))
    env.bad = {"bd1"}
    try:
        res = [(n.name, why) for n, why in kb.flush_offline()]
    except ValueError as e:
        res = [("raised", str(e))]
    check("what built comes first, then the failures, dependents first",
          [n for n, _ in res] == ["bok", "bd3", "bd2", "bd1"])
    check("a failed import chain leaves no trace",
          all(store.by_name(n) is None for n in ("bd1", "bd2", "bd3"))
          and store.by_name("bok").status == "proved")

    for i, (name, deps) in enumerate((("ba1", ()), ("ba2", ("ba1",))), 10):
        kb.add_declaration(name=name, kind="def", topic="t", statement=f"def {name} : Nat",
                           body=f":= {i}", depends_on=deps, meta=dict(imp))
    try:
        gone = [n.name for n, _ in kb.abandon_offline("stopped")]
    except ValueError as e:
        gone = [str(e)]
    check("an abandoned import chain leaves no trace, dependents first",
          gone == ["ba2", "ba1"] and store.by_name("ba1") is None and store.by_name("ba2") is None)

    # An imported definition and an imported theorem about it, both failing.
    # The definition is removed by the knowledge base, the theorem by the
    # caller (`aftd import`), which gets each node as soon as it is settled:
    # the theorem has to be gone before the definition goes (EconCSLib's
    # `CostM.parList` and `parList_nil` crashed a batch this way).
    kb.add_declaration(name="bm1", kind="def", topic="t", statement="def bm1 : Nat",
                       body=":= 21", meta=dict(imp))
    t = kb.add_declaration(name="bm2", kind="theorem", topic="t", statement="theorem bm2 : bm1 = bm1",
                           depends_on=("bm1",), meta=dict(imp))
    check("the theorem is stated on the queued definition", t.ok and store.by_name("bm2") is not None)
    kb.accept_proof(store.by_name("bm2"), ":= rfl", check=verified)
    env.bad = {"bm1"}
    order = []

    def caller(node, why):
        order.append(node.name)
        stored = store.get(node.id)
        if why and stored is not None and stored.kind == "theorem":
            store.remove_node(node.id)

    try:
        kb.flush_offline(after=caller)
        raised = ""
    except ValueError as e:
        raised = str(e)
    check("a failed definition with a failed imported theorem on it settles without error",
          raised == "" and order == ["bm2", "bm1"])
    check("neither leaves a trace", store.by_name("bm1") is None and store.by_name("bm2") is None)


if __name__ == "__main__":
    sys.exit(main())
