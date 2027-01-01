import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricAxisEndpoint

/-!
# hypermetric_axis_upper

Topic: combinatorics   Node: 92d2534c97b5

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Helper for the axial route to hypermetric_stationary_coordinates and the test of the inverse sign condition.

Take finite signed charges cᵢ≠0 of sum one at real positions xᵢ≥−1, with negative charges at positions <1. Assume ∑ⱼ cⱼ(xᵢ−xⱼ)/(1−xᵢxⱼ)=0 for all i, with division by zero giving zero. If b≥−1 bounds all positive positions from above, then every position is at most b.
-/

open Finset in
theorem hypermetric_axis_upper {I : Type*} [Fintype I]
    (x c : I → ℝ) (mass : ∑ i, c i = 1)
    (lo : ∀ i, -1 ≤ x i) (hi : ∀ i, c i < 0 → x i < 1)
    (nz : ∀ i, c i ≠ 0)
    (eq : ∀ i, ∑ j, c j * ((x i - x j) / (1 - x i*x j)) = 0)
    (b : ℝ) (bl : -1 ≤ b) (pos : ∀ i, 0 < c i → x i ≤ b) :
    ∀ i, x i ≤ b := by
  intro k
  by_contra! bad
  obtain ⟨a,_,ha⟩ := exists_max_image (univ : Finset I) x ⟨k,mem_univ _⟩
  have up (i) := ha i (mem_univ i)
  have lt := bad.trans_le (up k)
  have ne (i) (h : b < x i) : c i < 0 := by
    rcases lt_or_gt_of_ne (nz i) with h'|h'
    · exact h'
    · exact (h.not_ge (pos i h')).elim
  have u (i) : x i < 1 := (up i).trans_lt (hi a (ne a lt))
  let t := fun i => (1+x i)/(1-x i)
  have tp (i) : 0 ≤ t i := div_nonneg (by linarith only [lo i]) (sub_pos.mpr (u i)).le
  have ap : 0 < t a := div_pos (by linarith only [bl,lt]) (sub_pos.mpr (u a))
  have mono (i j) : t i ≤ t j ↔ x i ≤ x j := by
    unfold t
    rw [div_le_div_iff₀ (sub_pos.mpr (u i)) (sub_pos.mpr (u j))]
    constructor <;> intro e <;> nlinarith only [e]
  have id (i j) : (t i - t j)/(t i + t j) = (x i - x j)/(1-x i*x j) := by
    have h1 := sub_pos.mpr (u i)
    have h2 := sub_pos.mpr (u j)
    have diff : t i - t j = 2*(x i - x j)/((1-x i)*(1-x j)) := by
      unfold t
      field_simp
      ring
    have plus : t i + t j = 2*(1-x i*x j)/((1-x i)*(1-x j)) := by
      unfold t
      field_simp
      ring
    rw [diff,plus,div_div_div_cancel_right₀ (mul_pos h1 h2).ne',
      mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have eq' (i) : ∑ j, c j * ((t i-t j)/(t i+t j)) = 0 := by
    simp_rw [id,eq]
  have upper (i) := (mono i a).mpr (up i)
  have z := hypermetric_axis_endpoint t c tp mass eq' (t a) ap upper
  apply z.not_gt
  apply sum_neg'
  · intro i _
    split
    next h => exact (ne i (lt.trans_le ((mono a i).mp h.ge))).le
    next => exact le_rfl
  · exact ⟨a,mem_univ _,by rw [if_pos rfl]; exact ne a lt⟩
