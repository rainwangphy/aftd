import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileProjectionExposed

/-!
# coloring_profile_projection_price

Topic: information   Node: 809173c3c425

Provenance: helper lemma. OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Only grid loads through k=|Q∩R|z are needed in the projection argument. Cap the trial budget by the lesser of A+(c−1)k and s+z, using the zero load at the second cap. Return unused queries to the ordinary set and use monotonicity. This prices the first insertion in the adjacent-row problem, including arbitrary residual query subsets.

Suppose F is a finite set of rows on Fin n, R is a row of scaled size s=|R|z <1, 0<z<1, and ColoringProjection.Safe F z E holds. Suppose c≥1, A≤s+z and A+c s≤1. For every natural j≤|R| assume E+jz≤(1−s+jz)(A+c jz). For every W satisfying the signed recurrence on insert R F, all W(G) are positive. For any disjoint sets G and Q the charge on Q at G is at most A+(c−1)|Q∩R|z.
-/

namespace ColoringProjection

lemma cap_price {z E A c : ℝ} {n k : ℕ}
    (zp : 0 < z) (kn : k ≤ n) (sz : (n:ℝ)*z < 1)
    (ce : 1 ≤ c) (sm : A ≤ (n:ℝ)*z+z) (lg : A+c*((n:ℝ)*z) ≤ 1)
    (grid : ∀ j : ℕ, j ≤ n →
      E+(j:ℝ)*z ≤ (1-(n:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) :
    let L := min (A+(c-1)*((k:ℝ)*z)) ((n:ℝ)*z+z)
    (n:ℝ)*z+L ≤ 1 ∧ L ≤ (n:ℝ)*z+z ∧
      ∀ j : ℕ, j ≤ k → E ≤ (1-(n:ℝ)*z+(j:ℝ)*z)*L-((j:ℝ)*z)*((n:ℝ)*z-(j:ℝ)*z) := by
  intro L
  have slope : 0 ≤ c-1 := sub_nonneg.mpr ce
  refine ⟨?_,min_le_right _ _,?_⟩
  · have a := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr kn) zp.le) slope
    exact le_trans (add_le_add le_rfl (min_le_left _ _)) (by linarith only [lg,a])
  intro j hj
  have bound := grid j (hj.trans kn)
  have jp : 0 ≤ (j:ℝ)*z := by positivity
  have pn : 0 ≤ 1-(n:ℝ)*z+(j:ℝ)*z := add_nonneg (sub_nonneg.mpr sz.le) jp
  unfold L
  rcases min_choice (A+(c-1)*((k:ℝ)*z)) ((n:ℝ)*z+z) with h | h
  · rw [h]
    have cmp := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) zp.le) slope) pn
    linarith only [bound,cmp]
  rw [h]
  have base := grid 0 (Nat.zero_le _)
  simp only [Nat.cast_zero,zero_mul,add_zero] at base
  linarith only [base,mul_le_mul_of_nonneg_left sm (sub_nonneg.mpr sz.le),
    mul_nonneg jp zp.le,sq_nonneg ((j:ℝ)*z)]

end ColoringProjection

set_option maxHeartbeats 1700000

open ColoringProjection Finset in
theorem coloring_profile_projection_price {n : ℕ} {F : Finset (Finset (Fin n))}
    {R : Finset (Fin n)} {z E A c : ℝ} (zp : 0 < z) (zl : z < 1)
    (old : Safe F z E) (ss : (R.card:ℝ)*z < 1)
    (ce : 1 ≤ c) (sm : A ≤ (R.card:ℝ)*z+z) (lg : A+c*((R.card:ℝ)*z) ≤ 1)
    (grid : ∀ j : ℕ, j ≤ R.card →
      E+(j:ℝ)*z ≤ (1-(R.card:ℝ)*z+(j:ℝ)*z)*(A+c*((j:ℝ)*z))) :
    ∀ W, Rec (insert R F) z W → (∀ G, 0 < W G) ∧
      ∀ G Q, Disjoint G Q → charge (insert R F) W z G Q ≤
        A + (c-1)*(((Q ∩ R).card:ℝ)*z) := by
  have cap := insertVar (R := R) (M := univ) zp zl (toQueries zp old _) ss
    (fun k => A + (c-1)*((k:ℝ)*z)) (by
      intro k hk
      rw [univ_inter] at hk
      exact ⟨_,min_le_left _ _,cap_price zp hk ss ce sm lg grid⟩)
  intro W r
  obtain ⟨pos,bd⟩ := cap W r
  exact ⟨pos,fun G Q d => bd G Q d (subset_univ Q)⟩
