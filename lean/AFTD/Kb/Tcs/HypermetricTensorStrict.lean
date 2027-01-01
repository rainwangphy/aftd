import AFTD.Prelude

/-!
# hypermetric_tensor_strict

Topic: combinatorics   Node: 25e66137012a

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4, helper for the sign of stationary coordinates by reversing the transfer between the two index sets.

If A has strictly negative quadratic form on nonzero zero-sum real vectors and C is positive definite, every array of zero column sums with nonnegative quadratic form for A tensor C vanishes.
-/

open Matrix Finset in
theorem hypermetric_tensor_strict {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ≠ 0 → u ⬝ᵥ A *ᵥ u < 0)
    (hc : C.PosDef) (w : I × J → ℝ) (hw : ∀ j, ∑ i, w (i,j) = 0) :
    let H : Matrix (I × J) (I × J) ℝ := of fun p q => A p.1 q.1 * C p.2 q.2
    0 ≤ w ⬝ᵥ H *ᵥ w → w = 0 := by
  intro H
  obtain ⟨n,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hc.posSemidef
  let u := fun t i => ∑ j, w (i,j) * v t j
  have eq (t) : (∑ i, u t i) = 0 := by
    unfold u
    rw [sum_comm]
    simp only [← sum_mul, hw, zero_mul, sum_const_zero]
  have val (j l) : C j l = ∑ t, v t j * v t l := by
    rw [hv]
    simp [Matrix.sum_apply,Matrix.vecMulVec_apply]
  intro ge
  have id : w ⬝ᵥ H *ᵥ w = ∑ t, u t ⬝ᵥ A *ᵥ u t := by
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
  have zero (t) : u t = 0 := by
    by_contra h
    have bad : (∑ s, u s ⬝ᵥ A *ᵥ u s) < ∑ _s : Fin n, (0:ℝ) := by
      refine sum_lt_sum (fun s _ => ?_) ⟨t,mem_univ _,ha _ (eq t) h⟩
      by_cases q : u s = 0
      · simp [q]
      exact (ha _ (eq s) q).le
    rw [← id, sum_const_zero] at bad
    exact bad.not_ge ge
  ext ⟨i,j⟩
  let z : J → ℝ := fun l => w (i,l)
  have cz : C *ᵥ z = 0 := by
    ext l
    simp only [mulVec,dotProduct,val,Finset.sum_mul,Pi.zero_apply]
    rw [sum_comm]
    apply sum_eq_zero
    intro t _
    have u0 : (∑ r, z r * v t r) = 0 := congrFun (zero t) i
    simp_rw [show ∀ r, v t l * v t r * z r = v t l * (z r * v t r) from fun _ => by ring]
    rw [← mul_sum, u0, mul_zero]
  have nz : z = 0 := by
    by_contra ne
    have pos := hc.dotProduct_mulVec_pos ne
    simp [cz] at pos
  exact congrFun nz j
