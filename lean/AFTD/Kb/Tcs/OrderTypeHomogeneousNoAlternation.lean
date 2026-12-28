import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# order_type_homogeneous_no_alternation

Topic: combinatorics   Node: d0c7f977df19

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

Membership of an order-type homogeneous sequence in an open affine halfspace cannot alternate at d+2 increasing indices starting outside.
-/

set_option maxHeartbeats 1200000

/-- Membership of an order-type homogeneous sequence in an open affine halfspace cannot alternate at d+2 increasing indices starting outside. -/
theorem order_type_homogeneous_no_alternation {d n : ℕ} (p : Fin n → Fin d → ℝ)
    (hp : is_order_type_homogeneous d n p) (L : (Fin d → ℝ) →L[ℝ] ℝ) (b : ℝ) :
    ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, b < L (p (f j)) ↔ j.val % 2 = 1 := by
  rintro ⟨f, hf⟩
  let v (j : Fin (d+2)) := Matrix.vecCons (1 : ℝ) (p (f j))
  let M (j : Fin (d+2)) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun a k => v (j.succAbove k) a
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ j, 0 < s * (M j).det := by
    rcases hp with pos | neg
    · refine ⟨1, fun j => ?_⟩
      rw [one_mul]
      exact pos (j.succAboveOrderEmb.trans f)
    · refine ⟨-1, fun j => ?_⟩
      rw [neg_one_mul, neg_pos]
      exact neg (j.succAboveOrderEmb.trans f)
  let w (j : Fin (d+2)) := (-1 : ℝ) ^ j.val * (s * (M j).det)
  have hw (a : Fin (d+1)) : ∑ j, w j * v j a = 0 := by
    let A : Matrix (Fin (d+2)) (Fin (d+2)) ℝ :=
      fun i j => Matrix.vecCons (v j a) (v j) i
    have hA : A.det = 0 := by
      apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero a)
      funext j
      exact Matrix.cons_val_succ _ _ _
    have hM (j : Fin (d+2)) : A.submatrix Fin.succ j.succAbove = M j := by
      ext i k
      exact Matrix.cons_val_succ (v (j.succAbove k) a) (v (j.succAbove k)) i
    calc
      _ = s * A.det := by
        rw [Matrix.det_succ_row_zero, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hM j, show A 0 j = v j a from Matrix.cons_val_zero _ _]
        unfold w
        ring
      _ = 0 := by rw [hA, mul_zero]
  have hw₀ : ∑ j, w j = 0 := by
    simpa only [v, Matrix.cons_val_zero, mul_one] using hw 0
  have hwv : ∑ j, w j • p (f j) = 0 := by
    funext a
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v,
      Matrix.cons_val_succ] using hw a.succ
  have zero : ∑ j, w j * (b - L (p (f j))) = 0 := by
    have hl := congrArg L hwv
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hl
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw₀, hl, zero_mul, sub_zero]
  have strict (j : Fin (d+2)) (hj : j.val % 2 = 1) :
      0 < w j * (b - L (p (f j))) := by
    have hodd := Nat.odd_iff.mpr hj
    unfold w
    rw [hodd.neg_one_pow, neg_one_mul, neg_mul, ← mul_neg, neg_sub]
    exact mul_pos (hs j) (sub_pos.mpr ((hf j).mpr hj))
  refine (ne_of_gt (show 0 < ∑ j, w j * (b - L (p (f j))) from ?_)) zero
  apply Finset.sum_pos'
  · intro j _
    by_cases hj : j.val % 2 = 1
    · exact (strict j hj).le
    have heven : Even j.val := Nat.even_iff.mpr (by omega)
    unfold w
    rw [heven.neg_one_pow, one_mul]
    exact mul_nonneg (hs j).le (sub_nonneg.mpr (not_lt.mp (mt (hf j).mp hj)))
  · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, strict _ rfl⟩
