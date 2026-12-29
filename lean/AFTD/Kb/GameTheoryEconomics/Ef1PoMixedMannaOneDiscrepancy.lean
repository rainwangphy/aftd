import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaIntersectingReversals
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative

/-!
# ef1_po_mixed_manna_one_discrepancy

Topic: fair_division   Node: af5723b40e76

Provenance: helper lemma. IN-3334, OP-13, arXiv:1807.10684. Consequence of ef1_po_mixed_manna_intersecting_reversals. Compare v i x with r * v j x, and use the row with the larger scaled entry as the first row in the intersecting reversals theorem. For disjoint S and T choose the one omitting x. Its scaled value is identical, while every competitor has weakly larger value in the first row. Use Finset.sum_congr, Finset.sum_le_sum and Finset.mul_sum with positivity of r.

For three arbitrary real additive rows on m items, suppose two distinct agents i and j have the same values after multiplying row j by a fixed strictly positive real number r, except possibly on one specified item x. There is a complete Pareto efficient EF1 allocation, allowing at most one item deletion in total per comparison.
-/

open Finset
open MannaOrder

private lemma ef1_po_mixed_manna_one_discrepancy_mul_sum_le_sum_all {m : ℕ} (vi vj : Fin m → ℝ) (x : Fin m) (r : ℝ)
    (h : ∀ t, t ≠ x → vi t = r * vj t) (hx : r * vj x ≤ vi x)
    (T : Finset (Fin m)) :
    r * ∑ t ∈ T, vj t ≤ ∑ t ∈ T, vi t := by
  by_cases hxT : x ∈ T
  · conv_lhs => rw [← insert_erase hxT]
    conv_rhs => rw [← insert_erase hxT]
    rw [sum_insert (notMem_erase x T), sum_insert (notMem_erase x T), mul_add]
    have he : ∑ t ∈ T.erase x, vi t = r * ∑ t ∈ T.erase x, vj t := by
      have : ∑ t ∈ T.erase x, vi t = ∑ t ∈ T.erase x, (r * vj t) := by
        apply sum_congr rfl
        intro t ht
        apply h
        rintro rfl
        exact notMem_erase _ _ ht
      rw [this, ← mul_sum]
    rw [he]
    linarith
  · have he : ∑ t ∈ T, vi t = r * ∑ t ∈ T, vj t := by
      have : ∑ t ∈ T, vi t = ∑ t ∈ T, (r * vj t) := by
        apply sum_congr rfl
        intro t ht
        apply h
        rintro rfl
        exact hxT ht
      rw [this, ← mul_sum]
    rw [he]

private lemma ef1_po_mixed_manna_one_discrepancy_keeps_of_not_mem {m : ℕ} (vi vj : Fin m → ℝ) (x : Fin m) (r : ℝ) (hr : 0 < r)
    (h : ∀ t, t ≠ x → vi t = r * vj t) (hx : r * vj x ≤ vi x)
    (S : Finset (Fin m)) (hxS : x ∉ S) :
    keeps vi vj S := by
  intro T
  have hS : ∑ t ∈ S, vi t = r * ∑ t ∈ S, vj t := by
    have : ∑ t ∈ S, vi t = ∑ t ∈ S, (r * vj t) := by
      apply sum_congr rfl
      intro t ht
      apply h
      rintro rfl
      exact hxS ht
    rw [this, ← mul_sum]
  have hT := ef1_po_mixed_manna_one_discrepancy_mul_sum_le_sum_all vi vj x r h hx T
  constructor
  · intro hle
    have : r * ∑ t ∈ S, vj t ≤ r * ∑ t ∈ T, vj t := mul_le_mul_of_nonneg_left hle hr.le
    linarith
  · intro hlt
    have : r * ∑ t ∈ S, vj t < r * ∑ t ∈ T, vj t := mul_lt_mul_of_pos_left hlt hr
    linarith

theorem ef1_po_mixed_manna_one_discrepancy (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (i j : Fin 3) (ne : i ≠ j) (x : Fin m) (r : ℝ) (hr : 0 < r)
    (h : ∀ t, t ≠ x → v i t = r * v j t) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  by_cases hx : r * v j x ≤ v i x
  · apply ef1_po_mixed_manna_intersecting_reversals m v i j ne
    intro S T hdisj
    by_cases hxS : x ∈ S
    · right
      apply ef1_po_mixed_manna_one_discrepancy_keeps_of_not_mem (v i) (v j) x r hr h hx
      exact disjoint_left.mp hdisj hxS
    · left
      exact ef1_po_mixed_manna_one_discrepancy_keeps_of_not_mem (v i) (v j) x r hr h hx S hxS
  · have hx_lt : v i x < r * v j x := lt_of_not_ge hx
    have hr' : 0 < r⁻¹ := inv_pos.mpr hr
    have h' : ∀ t, t ≠ x → v j t = r⁻¹ * v i t := by
      intro t ht
      rw [h t ht, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    have hx' : r⁻¹ * v i x ≤ v j x := by
      have := mul_le_mul_of_nonneg_left hx_lt.le (inv_nonneg.mpr hr.le)
      rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul] at this
      exact this
    apply ef1_po_mixed_manna_intersecting_reversals m v j i ne.symm
    intro S T hdisj
    by_cases hxS : x ∈ S
    · right
      apply ef1_po_mixed_manna_one_discrepancy_keeps_of_not_mem (v j) (v i) x r⁻¹ hr' h' hx'
      exact disjoint_left.mp hdisj hxS
    · left
      exact ef1_po_mixed_manna_one_discrepancy_keeps_of_not_mem (v j) (v i) x r⁻¹ hr' h' hx' S hxS
