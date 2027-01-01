import AFTD.Prelude

/-!
# hypermetric_tensor_cnd

Topic: combinatorics   Node: bb0272118532

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let A have nonpositive real quadratic form on zero-sum vectors and C be PSD. The Kronecker product A⊗C has nonpositive quadratic form on arrays whose columns sum to zero.
-/

open Matrix Finset in
theorem hypermetric_tensor_cnd {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ⬝ᵥ A *ᵥ u ≤ 0)
    (hc : C.PosSemidef) (w : I × J → ℝ) (hw : ∀ j, ∑ i, w (i,j) = 0) :
    let H : Matrix (I × J) (I × J) ℝ := of fun p q => A p.1 q.1 * C p.2 q.2
    w ⬝ᵥ H *ᵥ w ≤ 0 := by
  intro H
  obtain ⟨n,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hc
  let u := fun t i => ∑ j, w (i,j) * v t j
  have eq (t) : (∑ i, u t i) = 0 := by
    unfold u
    rw [sum_comm]
    simp only [← sum_mul, hw, zero_mul, sum_const_zero]
  have val (j l) : C j l = ∑ t, v t j * v t l := by
    rw [hv]
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
  calc
    _ = ∑ t, u t ⬝ᵥ A *ᵥ u t := by
      simp only [dotProduct, mulVec, H, of_apply, Fintype.sum_prod_type, val, u]
      simp only [sum_mul,mul_sum]
      rw [show (∑ t, ∑ i, ∑ k, ∑ l, ∑ j, w (i,j)*v t j*(A i k*(w (k,l)*v t l))) =
          ∑ i, ∑ k, ∑ l, ∑ j, ∑ t, w (i,j)*v t j*(A i k*(w (k,l)*v t l)) from by
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun l _ => sum_congr rfl fun j _ => sum_congr rfl fun t _ => ?_
      ring
    _ ≤ 0 := sum_nonpos fun t _ => ha (u t) (eq t)
