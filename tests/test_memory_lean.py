"""Memory against real Lean: the elaborated-type fingerprint, the triviality
probe, and refutations built from a statement's own signature.

`tests/test_memory.py` checks the rules with a stub; this checks the parts that
read Lean's output. Run with `python3 tests/test_memory_lean.py` (needs the Lean
project; no API key). The REPL warms up once, ~2-3 minutes.
"""

from __future__ import annotations

import shutil
import sys
import tempfile
import types
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import Config
from aftd.kb import KnowledgeBase, Store
from aftd.lean import LeanEnv
from aftd.lean.source import type_fingerprint

FAILS = 0


def check(label: str, cond: bool, detail: str = "") -> None:
    global FAILS
    print(("  PASS  " if cond else "  FAIL  ") + label + (f"   {detail}" if detail and not cond else ""))
    if not cond:
        FAILS += 1


def main() -> int:
    tmp = Path(tempfile.mkdtemp(prefix="aftd-memlean-"))
    cfg = Config.load()
    cfg.db_path = tmp / "kb.sqlite3"
    cfg.workers = 1
    cfg.offline_gate = False  # modules go to a temp dir `lake build` cannot see
    store = Store(cfg.db_path)
    store.upsert_topic("t", domain="tcs", title="T", description="", target=5)
    holder: dict = {}
    env = LeanEnv(cfg, committed_log=lambda: holder["kb"].committed_log(),
                  log=lambda m: print("   [lean]", m))
    kb = KnowledgeBase(cfg, store, env)
    holder["kb"] = kb
    real_kb_dir = env.kb_dir
    env.kb_dir = tmp / "Kb"
    env.kb_dir.mkdir(parents=True, exist_ok=True)
    env.regenerate_root = lambda names: Path(tmp / "root.lean")  # type: ignore

    try:
        print("\n[1] the elaborated type sees through notation and names")
        t1 = env.elaborated_type("theorem d1 (a b : ℕ) (h : a ∣ b) : a ∣ b * 2")
        t2 = env.elaborated_type("theorem d2 (x y : ℕ) (hxy : Dvd.dvd x y) : Dvd.dvd x (y * 2)")
        t3 = env.elaborated_type("theorem d3 (a b : ℕ) (h : a ∣ b) : a ∣ b * 3")
        print(f"   d1 : {t1[:160]}")
        fp = type_fingerprint
        check("Lean gives the elaborated type", bool(t1), t1)
        check("`∣` and `Dvd.dvd`, other binder names: same fingerprint", t1 and fp(t1) == fp(t2),
              f"{t1}\n{t2}")
        check("a different constant: different fingerprint", fp(t1) != fp(t3))
        check("a statement that does not elaborate gives nothing",
              env.elaborated_type("theorem bad (n : ℕ) : n = undefined_thing") == "")

        print("\n[1b] elaborated fingerprint collisions are checked in Lean")
        a = "theorem cmp_a (n : ℕ) : n = n"
        b = "theorem cmp_b : ∀ m : ℕ, m = m"
        different = "theorem cmp_c (n : ℕ) : n + 1 = n + 1"
        check("binder notation and names compare equal", env.same_elaborated_type(a, b) is True)
        check("different conclusions compare unequal", env.same_elaborated_type(a, different) is False)
        check("an ill-formed comparison is inconclusive",
              env.same_elaborated_type(a, "theorem cmp_bad : missing_constant") is None)
        check("universe-polymorphic alpha renames compare equal",
              env.same_elaborated_type("theorem cmp_u {α : Type*} (x : α) : x = x",
                                       "theorem cmp_v {β : Type*} (x : β) : x = x") is True)
        check("different universe-polymorphic conclusions compare unequal",
              env.same_elaborated_type("theorem cmp_u {α : Type*} (x : α) : x = x",
                                       "theorem cmp_v {β : Type*} (x : β) : ∃ y : β, y = x") is False)
        check("renamed and reordered universe parameters compare equal",
              env.same_elaborated_type("theorem cmp_u.{u,v} (α : Type u) (β : Type v) : α = α ∧ β = β",
                                       "theorem cmp_v.{v,u} (α : Type u) (β : Type v) : α = α ∧ β = β") is True)
        too_many = ("theorem cmp_many.{u,v,w,x,y} (a : Type u) (b : Type v) "
                    "(c : Type w) (d : Type x) (e : Type y) : "
                    "a = a ∧ b = b ∧ c = c ∧ d = d ∧ e = e")
        check("large universe comparisons remain safely inconclusive",
              env.same_elaborated_type(too_many, too_many.replace("cmp_many", "cmp_many2")) is None)
        prefix = "let xs : Fin 400 → ℕ := ![" + ",".join(map(str, range(400))) + "]; "
        long_a = "theorem cmp_long_a : " + prefix + "∀ n : ℕ, xs 0 = n"
        long_b = "theorem cmp_long_b : " + prefix + "∃ n : ℕ, xs 0 = n"
        check("long types with the same printed prefix remain distinct",
              env.same_elaborated_type(long_a, long_b) is False)

        print("\n[2] the triviality probe")
        hb = cfg.trivial_probe_heartbeats
        r = env.trivial_probe("theorem p1 (n : ℕ) : n + 0 = n", hb)
        print(f"   n + 0 = n -> {r}")
        check("n + 0 = n is trivial", r is not None and r[0] == "trivial", str(r))
        r = env.trivial_probe("theorem p2 (p : ℕ) (hp : p.Prime) : 2 ≤ p", hb)
        print(f"   prime ≥ 2 -> {r}")
        check("a prime is at least 2: a duplicate of the Mathlib lemma",
              r is not None and r[0] == "duplicate_of" and r[1] == "Nat.Prime.two_le", str(r))
        check("whose proof text is a real proof", r is not None and "[" not in r[2], str(r))
        r = env.trivial_probe(
            "theorem p3 (n : ℕ) : (Finset.range (n + 1)).sum (fun i => i ^ 3) = "
            "((Finset.range (n + 1)).sum id) ^ 2", hb)
        print(f"   sum of cubes -> {r}")
        check("the sum of cubes is not closed outright", r is None, str(r))
        check("the REPL is still usable after the probes",
              env.elaborate("example : 1 + 1 = 2 := rfl").ok)

        print("\n[3] the gate, with Lean's fingerprint")
        res = kb.add_declaration(name="vac_dvd", kind="theorem", topic="t",
                                 statement="theorem vac_dvd (a b : ℕ) (h : a ∣ b) (h2 : b < 0) : a ∣ b * 5",
                                 origin="proposer")
        check("in", res.ok, res.reason)
        check("its elaborated fingerprint is recorded", bool(res.ok and res.node.meta.get("elab_fp")))
        kb.reject(res.node, "vacuous: no natural number is negative", verdict="vacuous")
        res = kb.add_declaration(name="vac_dvd2", kind="theorem", topic="t",
                                 statement="theorem vac_dvd2 (x y : ℕ) (hx : Dvd.dvd x y) (hy : y < 0) : "
                                 "Dvd.dvd x (y * 5)", origin="proposer")
        check("the same claim in other notation is refused", not res.ok and "vacuous" in res.reason,
              res.reason)
        res = kb.add_declaration(name="triv_orig", kind="theorem", topic="t",
                                 statement="theorem triv_orig (n : ℕ) : 0 + n = n", origin="proposer",
                                 meta={"provenance": "original", "source": "test"})
        check("a trivial original is refused by the probe", not res.ok, res.reason)
        print(f"   refusal: {res.reason[:160]}")
        res = kb.add_declaration(name="lit_add_zero", kind="theorem", topic="t",
                                 statement="theorem lit_add_zero (n : ℕ) : n + 0 = n", origin="proposer",
                                 meta={"provenance": "literature", "source": "folklore"})
        check("a trivial literature statement goes in already proved, by Lean",
              res.ok and res.node.status == "proved", res.reason)
        res = kb.add_declaration(name="lit_prime_two_le", kind="theorem", topic="t",
                                 statement="theorem lit_prime_two_le (p : ℕ) (hp : p.Prime) : 2 ≤ p",
                                 origin="proposer", meta={"provenance": "literature", "source": "x"})
        check("a restated Mathlib lemma is refused, naming it",
              not res.ok and "Nat.Prime.two_le" in res.reason, res.reason)

        print("\n[4] a refutation is the negation of the statement, checked by Lean")
        res = kb.add_declaration(name="fls", kind="theorem", topic="t",
                                 statement="theorem fls (n : ℕ) : n < 5", origin="proposer")
        check("a false statement goes in (it type-checks)", res.ok, res.reason)
        ref = kb.add_refutation(res.node, ":= by intro h; exact absurd (h 7) (by decide)",
                                "n = 7", origin="prover")
        check("its refutation is proved", ref.ok and ref.node.status == "proved", ref.reason)
        check("the original is retired", store.by_name("fls").status == "rejected")
        row = kb.memory.get(kb.memory.node_fp(store.by_name("fls")))
        check("and remembered as disproved", row is not None and row["verdict"] == "disproved", str(row))

        let_statement = ("theorem fls_local (n : ℕ) :\n"
                         "    let x := n\n"
                         "    let y := x + 1\n"
                         "    y < n")
        local = kb.add_declaration(name="fls_local", kind="theorem", topic="t",
                                   statement=let_statement, origin="proposer")
        check("a false statement with local bindings goes in", local.ok, local.reason)
        if local.ok:
            local_ref = kb.add_refutation(local.node,
                ":= by intro h; have bad := h 0; norm_num at bad",
                "n = 0", origin="prover")
            check("the local-binding refutation elaborates and proves",
                  local_ref.ok and local_ref.node.status == "proved", local_ref.reason)
            check("the local-binding original is retired",
                  store.by_name("fls_local").status == "rejected")
        closed_statement = ("theorem fls_local_closed :\n"
                            "    let x : ℕ := 0\n"
                            "    x > 0")
        closed = kb.add_declaration(name="fls_local_closed", kind="theorem", topic="t",
                                    statement=closed_statement, origin="proposer")
        check("a closed false statement with a local binding goes in", closed.ok, closed.reason)
        if closed.ok:
            closed_ref = kb.add_refutation(closed.node,
                ":= by intro h; norm_num at h", "0 is not positive", origin="prover")
            check("the closed local-binding refutation proves",
                  closed_ref.ok and closed_ref.node.status == "proved", closed_ref.reason)

        print("\n[5] record_counterexample checks the proof against the conjecture")
        from aftd.agents.proposer import Proposer

        prop = Proposer.__new__(Proposer)
        prop.kb, prop._topic, prop.name = kb, "t", "proposer"
        out = prop._counterexample({"statement": "theorem conj (n : ℕ) : n ^ 2 ≠ n",
                                    "refutation": "by intro h; exact h 1 (by decide)",
                                    "counterexample": "n = 1"})
        check("a valid refutation is recorded", not out.is_error, out.content)
        out = prop._counterexample({"statement": "theorem conj2 (n : ℕ) : n + 1 ≠ n",
                                    "refutation": "by intro h; exact h 1 (by decide)",
                                    "counterexample": "n = 1 (wrong)"})
        check("a refutation of a true statement is refused", out.is_error, out.content)
        r = kb.add_declaration(name="conj_again", kind="theorem", topic="t",
                               statement="theorem conj_again (m : ℕ) : m ^ 2 ≠ m", origin="proposer")
        check("the disproved conjecture cannot be proposed again", not r.ok and "disproved" in r.reason,
              r.reason)
        print("\n[6] how a new statement relates to its baseline")
        flt = ("theorem flt_b : ∀ n : ℕ, 3 ≤ n → ∀ a b c : ℕ, 0 < a → 0 < b → "
               "a ^ n + b ^ n ≠ c ^ n")
        same = ("theorem flt_c : ∀ m : ℕ, 3 ≤ m → ∀ x y z : ℕ, 0 < x → 0 < y → "
                "x ^ m + y ^ m ≠ z ^ m")
        four = "theorem flt4 : ∀ a b c : ℕ, 0 < a → 0 < b → a ^ 4 + b ^ 4 ≠ c ^ 4"
        hb = cfg.trivial_probe_heartbeats
        r = env.implies(flt, same, hb)
        check("a renamed copy follows from the baseline", r == "yes", r)
        r = env.implies(flt, four, hb)
        print(f"   baseline => the n = 4 case: {r}")
        check("a special case does not come out as 'trivial'", r in ("yes", "unknown"), r)
        r = env.implies(four, flt, hb)
        check("the general case does not follow from one instance", r == "unknown", r)
        r = env.implies(flt, "theorem tz (n : ℕ) : n + 0 = n", hb)
        check("a goal automation closes alone is reported as such", r == "trivial", r)
        r = env.implies("Nat.Prime.two_le", "theorem g2 (p : ℕ) (hp : p.Prime) : 2 ≤ p", hb)
        print(f"   Mathlib constant as baseline: {r}")
        check("a Mathlib constant works as the assumption", r == "yes", r)
        check("the REPL is still usable after the implication probes",
              env.elaborate("example : 2 + 2 = 4 := rfl").ok)

        print("\n[7] renaming a proved node with private helpers")
        node = store.add_node(
            name="rename_helper_old", kind="theorem", topic="t", status="proved",
            statement="theorem rename_helper_old : True", proof=":= rename_private_helper",
            meta={"helpers": "private theorem rename_private_helper : True := trivial"},
        )
        result = kb.rename(node, "rename_helper_new", reason="test private helpers")
        check("rename verifies even when the old private helper is loaded",
              result.ok and store.by_name("rename_helper_new") is not None, result.reason)
    finally:
        env.shutdown()
        env.kb_dir = real_kb_dir
        shutil.rmtree(tmp, ignore_errors=True)

    print(f"\n{'ALL PASSED' if FAILS == 0 else f'{FAILS} FAILURE(S)'}")
    return 1 if FAILS else 0


if __name__ == "__main__":
    sys.exit(main())
