import AFTD.Prelude
import AFTD.Kb.Tcs.Nae3satFormulaCode
import AFTD.Kb.Tcs.NAEtoColorIsSatisfiable
import AFTD.Kb.Tcs.NAEtoColorNAESat3

/-!
# nae3sat_bool_language

Topic: np_completeness   Node: 5f7b64091567

Provenance: helper lemma. step towards op2182_ks2_distinct_np_hard

The language over Bool of all binary words that are the code nae3sat_formula_code n f of some satisfiable NAE-3-SAT instance f on n variables (Not-All-Equal semantics, NAEtoColor.IsSatisfiable).
-/

/-- Language of binary codes of satisfiable NAE-3-SAT instances. -/
def nae3sat_bool_language : Language Bool := {w | ∃ (n : ℕ) (f : NAEtoColor.NAESat3 (Fin n)),
    nae3sat_formula_code n f = w ∧ NAEtoColor.IsSatisfiable f}
