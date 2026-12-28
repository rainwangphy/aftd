import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# order_type_homogeneous_zeros

Topic: combinatorics   Node: c065b61d1090

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

A nonzero affine function vanishes on at most d rows of an order-type homogeneous sequence in dimension d.
-/

set_option maxHeartbeats 1600000

/-- A nonzero affine function vanishes on at most d rows of an order-type homogeneous sequence in dimension d. -/
theorem order_type_homogeneous_zeros {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (F : (Fin d → ℝ) →L[ℝ] ℝ) (a : ℝ) (hne : ∃ x, F x ≠ a) :
    (Finset.univ.filter fun j => F (p j) = a).card ≤ d := by
  classical
  let S := Finset.univ.filter fun j => F (p j) = a
  by_contra! h
  change d+1 ≤ S.card at h
  let f := (Fin.castLEOrderEmb h).trans (S.orderEmbOfFin rfl)
  have hz (j) : F (p (f j)) = a :=
    (Finset.mem_filter.mp (show f j ∈ S from S.orderEmbOfFin_mem rfl _)).2
  let v (x : Fin d → ℝ) := Matrix.vecCons (1 : ℝ) x
  let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => v (p (f j)) i
  have unit : IsUnit M.det := by
    apply isUnit_iff_ne_zero.mpr
    rcases hp with pos|neg
    · exact (pos f).ne'
    · exact (neg f).ne
  obtain ⟨x,hx⟩ := hne
  let u := Matrix.mulVec M⁻¹ (v x)
  have hu : Matrix.mulVec M u = v x := by
    unfold u
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M unit, Matrix.one_mulVec]
  have hu1 : ∑ j, u j = 1 := by
    simpa only [Matrix.mulVec,dotProduct,M,v,Matrix.cons_val_zero,one_mul] using congrFun hu 0
  have sum : ∑ j, u j • p (f j) = x := by
    funext i
    simpa only [Matrix.mulVec,dotProduct,M,v,Matrix.cons_val_succ,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun hu i.succ
  apply hx
  rw [← sum,map_sum]
  simp only [map_smul,hz,smul_eq_mul,← Finset.sum_mul,hu1,one_mul]
