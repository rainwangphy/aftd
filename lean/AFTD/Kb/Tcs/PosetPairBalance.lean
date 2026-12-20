import AFTD.Prelude
import AFTD.Kb.Tcs.PosetLinearExtensions

/-!
# poset_pair_balance

Topic: combinatorics   Node: d1403d7bd765

Provenance: formalization of a published result. Source: arXiv:2612.29035 Section 1

The balance of a pair of elements `x, y : Fin n` in a binary relation `le` on `Fin n`, defined as `0` if `le` has no linear extensions, and otherwise as `min(e(le; x < y), e(le; y < x)) / e(le)`, where `e(le)` is the cardinality of `poset_linear_extensions le` and `e(le; u < v)` is the number of linear extensions `σ` in which `σ u < σ v`.
-/

/-- The balance min(e(x < y), e(y < x)) / e(P) of a pair of elements. -/
noncomputable def poset_pair_balance {n : ℕ} (le : Fin n → Fin n → Prop) (x y : Fin n) : ℚ := by
  classical
  let L := poset_linear_extensions le
  let total : ℚ := L.card
  exact if total = 0 then 0 else
    let exy : ℚ := (L.filter (fun σ => σ x < σ y)).card
    let eyx : ℚ := (L.filter (fun σ => σ y < σ x)).card
    min exy eyx / total
