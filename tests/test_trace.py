"""Proof traces: Lean's goals at each tactic, kept for the site's stepper.

No Lean and no API key: a canned REPL answer (shaped like the real one, with
`allTactics` and `infotree: "original"`) stands in for Lean. Checked: what a
trace keeps and what the caps cut, the rename that keeps a dotted name's
namespace (and the columns it moves), where traces are stored and when they
count as current, what `aftd trace` selects, and that the snapshot and the
publish carry traces as files of their own.
"""

from __future__ import annotations

import json
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "tests"))
sys.path.insert(0, str(ROOT / "platform" / "web"))

import aftd.agents.interpreter as interp_mod  # noqa: E402
from aftd.agents.interpreter import (  # noqa: E402
    Interpreter,
    TacticStep,
    fresh_copy,
    infotree_states,
    own_namespaces,
    save_trace,
    source_hash,
    split_goals,
    stored_trace,
    trace_record,
)
from aftd.config import Config  # noqa: E402
from aftd.kb import Store  # noqa: E402
from aftd.lean import CheckResult, Diagnostic  # noqa: E402
from aftd import tracing  # noqa: E402

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label
          + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def node_tree(start, finish, before, after, children=(), name="x"):
    return {"kind": "TacticInfo", "children": list(children), "node": {
        "name": name, "goalsBefore": before, "goalsAfter": after,
        "stx": {"pp": "", "kind": name, "argKinds": [],
                "range": {"synthetic": False,
                          "start": {"line": start[0], "column": start[1]},
                          "finish": {"line": finish[0], "column": finish[1]}}}}}


class ReplStub:
    """Answers `elaborate` like the REPL would for the source given: the
    tactics at `rows` (line, col, end col, before, after) of the *copy* it is
    sent, which it locates by text. `fail_if` makes a copy containing that
    text fail, as Lean would."""

    def __init__(self, tactics: list[str], fail_if: str = ""):
        self.tactics = tactics
        self.fail_if = fail_if
        self.sources: list[str] = []

    def elaborate(self, source, *, all_tactics=False, infotree=None, **kw):
        self.sources.append(source)
        if self.fail_if and self.fail_if in source:
            return CheckResult(ok=False, diagnostics=[
                Diagnostic("error", 2, 0, "Function expected at\n  count")])
        lines = source.split("\n")
        tacs, trees = [], []
        for k, tac in enumerate(self.tactics):
            for i, line in enumerate(lines, 1):
                col = line.find(tac)
                if col >= 0:
                    before = [f"h : P\n⊢ goal {k}"]
                    after = [f"h : P\n⊢ goal {k + 1}"] if k + 1 < len(self.tactics) else []
                    tacs.append({"pos": {"line": i, "column": col},
                                 "endPos": {"line": i, "column": col + len(tac)},
                                 "tactic": tac, "goals": "\n\n".join(before),
                                 "usedConstants": ["Nat.succ_le", "foo._simp_1",
                                                   "Nat.foo_aftdTrace"]})
                    trees.append(node_tree((i, col), (i, col + len(tac)), before, after))
                    break
        return CheckResult(ok=True, tactics=tacs, infotree=[
            node_tree((1, 0), (len(lines), 0), [], [], trees, name="Lean.Parser.Term.byTactic")])


def main() -> int:
    print("1. the info tree: goals after each tactic")
    probe = [node_tree((3, 2), (8, 24), ["g0"], [], name="tacticSeq", children=[
        node_tree((3, 2), (3, 13), ["g0"], ["l", "r"], name="constructor"),
        node_tree((4, 4), (4, 24), ["l"], ["l2"], name="rwSeq", children=[
            node_tree((4, 4), (4, 24), ["inner"], ["inner after"], name="rewrite")]),
    ])]
    st = infotree_states(probe)
    check("each tactic's span maps to its goals before and after",
          st[(3, 2, 3, 13)] == (["g0"], ["l", "r"]), str(st))
    check("the outermost node of a span wins", st[(4, 4, 4, 24)] == (["l"], ["l2"]))
    check("a malformed tree is read as nothing, not an error",
          infotree_states([{"node": None}, 3, {"children": "x"}]) == {})
    check("the REPL's one-string state splits into goals",
          split_goals("case a\nh : P\n⊢ Q\n\ncase b\n⊢ R") == ["case a\nh : P\n⊢ Q", "case b\n⊢ R"]
          and split_goals("no goals") == [] and split_goals("") == [])

    print("2. a fresh copy that keeps its namespaces")
    src = ("set_option autoImplicit true in\n/-- The count is positive. -/\n"
           "theorem Nat.foo (h0 : f 0 = 0) : count p n > 0 := by grind\n")
    copy, shifts = fresh_copy(src.strip())
    check("a dotted name is renamed in place, in its namespace",
          "theorem Nat.foo_aftdTrace (h0" in copy, copy)
    check("a source with dotted names wants the rename", own_namespaces(src))
    check("a plain one keeps the namespace wrapper",
          not own_namespaces("theorem foo : P := by simp\nlemma bar : Q := h"))
    check("a namespace block of its own wants the rename too",
          own_namespaces("namespace Foo\ntheorem bar : P := by simp\nend Foo"))
    two, sh = fresh_copy("theorem a : P := h\ntheorem «b c» : Q := by simp\ndef f.{u} : Type u := X")
    check("guillemets keep the suffix inside, universes stay outside",
          "«b c_aftdTrace»" in two and "def f_aftdTrace.{u}" in two, two)

    print("3. tracing: positions mapped back to the source shown")
    cfg = Config()
    tmp = Path(tempfile.mkdtemp(prefix="aftd-trace-"))
    cfg.db_path = tmp / "kb.sqlite3"
    store = Store(cfg.db_path)
    dotted = store.add_node(
        name="Nat.foo", kind="theorem", topic="t", status="proved",
        statement="set_option autoImplicit true in\ntheorem Nat.foo (h0 : f 0 = 0) : count p n > 0",
        proof=":= by grind", doc="The count is positive.")
    s = dotted.source()
    stub = ReplStub(["grind"], fail_if="namespace AFTDInterpret")
    it = Interpreter(cfg, None, store, env=stub)
    tr = it.trace(s)
    check("a dotted name is traced from the renamed copy, not the wrapper",
          tr is not None and stub.sources[0].startswith("set_option") and len(stub.sources) == 1,
          str(stub.sources))
    line = s.split("\n")[2]
    check("the tactic's column is the one in the source shown, not in the copy",
          tr and (tr[0].line, tr[0].col, tr[0].end_col)
          == (3, line.find("grind"), line.find("grind") + 5), str(tr and tr[0]))
    check("goals after come from the info tree", tr and tr[0].goals_after == [], str(tr))
    check("the renamed copy's names are mapped back in `used`",
          tr and "Nat.foo" in tr[0].used and "Nat.foo_aftdTrace" not in tr[0].used)

    plain = store.add_node(name="bar", kind="theorem", topic="t", status="proved",
                           statement="theorem bar : P", proof=":= by\n  intro h\n  exact h")
    stub = ReplStub(["intro h", "exact h"])
    it = Interpreter(cfg, None, store, env=stub)
    tr = it.trace(plain.source())
    check("a plain name is traced in the namespace wrapper, lines shifted back",
          stub.sources[0].startswith("namespace AFTDInterpret\n") and [t.line for t in tr] == [2, 3],
          str(tr))
    stub = ReplStub(["intro h", "exact h"], fail_if="namespace AFTDInterpret")
    it = Interpreter(cfg, None, store, env=stub)
    tr = it.trace(plain.source())
    check("when the wrapper fails, the rename is tried",
          len(stub.sources) == 2 and tr and [t.line for t in tr] == [2, 3], str(stub.sources))
    stub = ReplStub(["intro h"], fail_if="intro")
    it = Interpreter(cfg, None, store, env=stub)
    check("a proof that elaborates neither way: no trace, and the reason kept",
          it.trace(plain.source()) is None and "Function expected" in it.last_trace_error)
    it = Interpreter(cfg, None, store, env=None)
    check("no Lean: nothing traced and nothing to record",
          it.trace(plain.source()) is None and not save_trace(store, plain, it))

    print("4. the record: interned, capped, counted")
    steps = [TacticStep(2, 2, "intro h", "h : P\n⊢ Q", ["Foo.bar", "foo.proof_1"], 2, 9,
                        ["h : P\n⊢ Q"], ["h : P\nh2 : R\n⊢ Q"]),
             TacticStep(3, 3, "exact h", "h : P\nh2 : R\n⊢ Q", [], 2, 9,
                        ["h : P\nh2 : R\n⊢ Q"], None),
             TacticStep(1, 1, "outer", "", [], 30, 40, [], []),
             TacticStep(99, 99, "outside", "", [], 0, 1, [], [])]
    rec = trace_record(steps, plain.source())
    check("steps outside the source are dropped, the rest in source order",
          [s["line"] for s in rec["steps"]] == [1, 2, 3], str(rec["steps"]))
    check("a repeated hypothesis line is stored once", rec["lines"].count("h : P") == 1, str(rec))
    check("one tactic's after is the next one's before, by index",
          rec["steps"][1]["after"] == rec["steps"][2]["before"])
    check("an unknown after stays unknown (None), no goals stays []",
          rec["steps"][2]["after"] is None and rec["steps"][0]["after"] == [])
    check("side constants are left out of `used`", rec["steps"][1]["used"] == ["Foo.bar"])
    check("it is tied to the source", rec["source_hash"] == source_hash(plain.source()))
    check("nothing was cut", rec["truncated"] is False and rec["steps_total"] == 3)
    goals = "\n".join(f"(goal {i})" for i in range(200))
    many = [TacticStep(2, 2, "x" * 1000, goals, [], 0, 1, [goals] * 30, ["y" * 10_000])
            for _ in range(interp_mod.TRACE_MAX_STEPS + 5)]
    big = trace_record(many, "theorem t : P := by\n  x\n")
    check("at most TRACE_MAX_STEPS steps, and the total is counted",
          len(big["steps"]) <= interp_mod.TRACE_MAX_STEPS
          and big["steps_total"] == len(many) and big["truncated"])
    check("a long tactic is cut", len(big["steps"][0]["tactic"]) <= interp_mod.TRACE_MAX_TACTIC_CHARS + 2)
    check("a state with too many goals keeps TRACE_MAX_GOALS and counts the rest",
          len(big["steps"][0]["before"]) == interp_mod.TRACE_MAX_GOALS
          and big["steps"][0]["more_before"] == 30 - interp_mod.TRACE_MAX_GOALS)
    long_goal = "\n".join(big["lines"][i] for i in big["goals"][big["steps"][0]["after"][0]])
    check("a huge goal is cut, and says so",
          len(long_goal) < 10_000 and long_goal.endswith("(goal truncated)"))
    check("a capped trace stays small",
          len(json.dumps(big, ensure_ascii=False)) < 2 * interp_mod.TRACE_MAX_CHARS,
          str(len(json.dumps(big))))

    print("5. stored beside the node, not in it")
    before_meta = store.get(plain.id).updated_at
    stub = ReplStub(["intro h", "exact h"])
    it = Interpreter(cfg, None, store, env=stub)
    it.trace(plain.source())
    check("save_trace stores what was traced", save_trace(store, plain, it))
    check("it reads back while the source is unchanged",
          stored_trace(store, plain) is not None and len(stored_trace(store, plain)["steps"]) == 2)
    check("the node is untouched: no meta, same `updated_at` (the site's Verified date)",
          "trace" not in store.get(plain.id).meta and store.get(plain.id).updated_at == before_meta)
    store.update(plain.id, proof=":= by\n  intro h\n  exact (h)")
    check("a changed proof makes the stored trace stale",
          stored_trace(store, store.get(plain.id)) is None)
    stub = ReplStub(["grind"], fail_if="grind")
    it = Interpreter(cfg, None, store, env=stub)
    it.trace(dotted.source())
    save_trace(store, dotted, it)
    row = store.trace_row(dotted.id)
    check("a proof that did not re-elaborate is recorded with its reason",
          row is not None and not row["data"] and "Function expected" in row["error"])

    print("6. aftd trace: what it selects")
    fresh = store.add_node(name="baz", kind="theorem", topic="t", status="proved",
                           statement="theorem baz : P", proof=":= by\n  exact bar")
    store.add_edge(plain.id, fresh.id)
    store.add_node(name="d", kind="def", topic="t", status="proved",
                   statement="def d : Nat", proof=":= 1")
    todo, skipped = tracing.select(store)
    names = [n.name for n in todo]
    check("theorems without a current trace: the stale one and the new one",
          set(names) == {"bar", "baz"}, str(names))
    check("a failure is not retried unless asked", "Nat.foo" not in names and skipped == 1)
    todo, _ = tracing.select(store, retry_failed=True)
    check("--retry-failed takes it again", "Nat.foo" in [n.name for n in todo])
    todo, _ = tracing.select(store, limit=1)
    check("--limit", len(todo) == 1)
    todo, skipped = tracing.select(store, ["baz"])
    check("by name", [n.name for n in todo] == ["baz"])
    try:
        tracing.select(store, ["d"])
        check("a definition is refused by name", False)
    except ValueError:
        check("a definition is refused by name", True)
    log = tracing.closure_log(store, [fresh])
    check("the closure replays only what a theorem stands on",
          [i for i, _ in log] == [plain.id], str(log))
    check("and nothing for a theorem that stands on nothing",
          tracing.closure_log(store, [store.get(plain.id)]) == [])

    print("7. the snapshot: a flag in kb.json, the trace in a file of its own")
    from snapshot import snapshot, trace_file, write_traces
    from build import slug
    snap_cfg = Config()
    snap_cfg.db_path = cfg.db_path
    stub = ReplStub(["intro h", "exact (h)"])
    it = Interpreter(cfg, None, store, env=stub)
    cur = store.get(plain.id)
    it.trace(cur.source())
    save_trace(store, cur, it)
    traces: dict = {}
    snap = snapshot(snap_cfg, tmp / "no-funding.json", traces=traces)
    by = {d["name"]: d for d in snap["declarations"]}
    check("a traced theorem is flagged with its step count",
          by["bar"]["trace"] == {"steps": 2, "truncated": False}, str(by["bar"].get("trace")))
    check("an untraced one is not", by["baz"]["trace"] is None and by["Nat.foo"]["trace"] is None)
    check("the trace itself is not in kb.json", "goals" not in json.dumps(by["bar"]))
    check("it is handed back by name, with its name", traces.get("bar", {}).get("name") == "bar"
          and set(traces) == {"bar"})
    check("trace files are named as the site's URLs are",
          all(trace_file(n) == slug(n) + ".json" for n in ("bar", "Nat.foo", "a'b", "x/y")))
    out = tmp / "traces"
    out.mkdir()
    (out / "gone.json").write_text("{}")
    w, r = write_traces(traces, out)
    check("written, and a trace whose theorem is gone removed",
          (w, r) == (1, 1) and sorted(p.name for p in out.iterdir()) == ["bar.json"])
    check("an unchanged trace is not rewritten", write_traces(traces, out) == (0, 0))

    print("8. publish: traces go to web/data/traces, and the message counts them")

    from publish import TRACES, Changes, message, publish
    from test_publish import decl, git, put, snap as psnap, source_tree
    ch = Changes(added=[f"{TRACES}/bar.json", f"{TRACES}/baz.json", "web/data/kb.json.gz"])
    msg = message(psnap(decl("alpha")), psnap(decl("alpha")), ch)
    check("trace files are not listed as site files",
          "Site and repository files" not in msg and "2 proof traces" in msg, msg)
    with tempfile.TemporaryDirectory() as t:
        src, target = Path(t) / "src", Path(t) / "dst"
        source_tree(src, ["alpha"])
        target.mkdir()
        git(target, "init", "-q", "-b", "main")
        git(target, "config", "user.name", "t")
        git(target, "config", "user.email", "t@t")
        put(target, "LICENSE", "x")
        git(target, "add", "-A")
        git(target, "commit", "-q", "-m", "init")
        quiet = lambda *a: None  # noqa: E731
        publish(target, psnap(decl("alpha")), src_root=src, site_checks=False, log=quiet,
                traces={"alpha": {"name": "alpha", "steps": []}})
        files = set(git(target, "ls-files").split())
        check("a trace is committed as its own file", f"{TRACES}/alpha.json" in files, str(files))
        publish(target, psnap(decl("alpha"), generated="2026-10-01T00:00:00Z"), src_root=src,
                site_checks=False, log=quiet)
        files = set(git(target, "ls-files").split())
        check("a publish without traces leaves them alone", f"{TRACES}/alpha.json" in files)
        publish(target, psnap(decl("alpha"), generated="2026-10-02T00:00:00Z"), src_root=src,
                site_checks=False, log=quiet, traces={})
        files = set(git(target, "ls-files").split())
        check("and one with none removes them", f"{TRACES}/alpha.json" not in files, str(files))

    print(f"\n{'ALL PASSED' if not FAILS else str(FAILS) + ' FAILED'}")
    return 1 if FAILS else 0


def test_trace_interpret_snapshot_publish():
    assert main() == 0


if __name__ == "__main__":
    sys.exit(main())
