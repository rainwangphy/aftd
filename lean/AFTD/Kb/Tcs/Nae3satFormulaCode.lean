import AFTD.Prelude
import AFTD.Kb.Tcs.NatSelfDelimitingCode
import AFTD.Kb.Tcs.NAEtoColorNAEclause
import AFTD.Kb.Tcs.NAEtoColorNAESat3

/-!
# nae3sat_formula_code

Topic: np_completeness   Node: 1affe2da9fb0

Provenance: helper lemma. step towards op2182_ks2_distinct_np_hard

The binary code of a NAE-3-SAT instance: the number n of variables written in the knowledge base's prefix-free self-delimiting natural encoding nat_self_delimiting_code, followed by the codes of the clauses in order, where a clause with variable indices v0, v1, v2 contributes nat_self_delimiting_code v0.val ++ nat_self_delimiting_code v1.val ++ nat_self_delimiting_code v2.val.
-/

/-- Self-delimiting binary code of a NAE-3-SAT instance on n variables. -/
def nae3sat_formula_code (n : ℕ) (f : NAEtoColor.NAESat3 (Fin n)) : List Bool := nat_self_delimiting_code n ++
    (f.map (fun cl => nat_self_delimiting_code cl.v0.val ++ nat_self_delimiting_code cl.v1.val ++
      nat_self_delimiting_code cl.v2.val)).flatten
