import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStationaryTensor

/-!
# hypermetric_transfer_spectral_gap

Topic: combinatorics   Node: 3a07bf863efb

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Let A be symmetric and nonpositive on the zero-sum subspace, C positive semidefinite, and L have s+1 rows and s columns summing individually to one. Assume the three stationary Gram identities of hypermetric_stationary_tensor. Let p sum to one with Ap=1 and L1=1−p, and assume Cy=1 for some y. For every x with xᵀAx<0 one has ‖LᵀAx‖²−∑ᵢ(1−2pᵢ)(Ax)ᵢ²>xᵀAx.
-/

open Matrix Finset in
theorem hypermetric_transfer_spectral_gap {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ) (L : Matrix I J ℝ)
    (sym : Aᵀ = A)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ⬝ᵥ A *ᵥ u ≤ 0)
    (hc : C.PosSemidef)
    (mass : ∀ j, ∑ i, L i j = 1)
    (pp : ∀ i k, A i k * (L i ⬝ᵥ C *ᵥ L k) = 1 - if i = k then 1 else 0)
    (qq : ∀ j l, (Lᵀ j ⬝ᵥ A *ᵥ Lᵀ l) * C j l = 1 + if j = l then 1 else 0)
    (r : ∀ i j, (A i ⬝ᵥ Lᵀ j) * (L i ⬝ᵥ C j) = 1)
    (p : I → ℝ) (psum : ∑ i, p i = 1)
    (rows : ∀ i, ∑ l, L i l = 1 - p i)
    (base : ∀ i, A i ⬝ᵥ p = 1)
    (card : Fintype.card I = Fintype.card J + 1)
    (y : J → ℝ) (cy : ∀ j, C j ⬝ᵥ y = 1)
    (x : I → ℝ) (nx : x ⬝ᵥ A *ᵥ x < 0) :
    (∑ j, (Lᵀ j ⬝ᵥ A *ᵥ x)^2) - (∑ i, (1-2*p i)*(A i ⬝ᵥ x)^2) >
      x ⬝ᵥ A *ᵥ x := by
  let c := y ⬝ᵥ C *ᵥ y
  have frame (z : I → ℝ) :
      (z ⬝ᵥ A *ᵥ z) * c + (∑ i, ((A i ⬝ᵥ z)*(1-p i))^2) ≤
        ∑ j, (Lᵀ j ⬝ᵥ A *ᵥ z)^2 := by
    have f := hypermetric_stationary_tensor A C L sym ha hc mass pp qq r z y
    have g (i) : L i ⬝ᵥ C *ᵥ y = 1-p i := by
      change (∑ j, L i j * (C j ⬝ᵥ y)) = _
      simp only [cy,mul_one,rows]
    simp only [g,cy,mul_one] at f
    exact f
  have cp : c < 1 := by
    have f := frame p
    have pv : p ⬝ᵥ A *ᵥ p = 1 := by
      change (∑ i, p i * (A i ⬝ᵥ p)) = _
      simp only [base,mul_one,psum]
    have lv (j) : Lᵀ j ⬝ᵥ A *ᵥ p = 1 := by
      change (∑ i, L i j * (A i ⬝ᵥ p)) = _
      simp only [base,mul_one,mass]
    have e (i) : (1-p i)^2 = 1 - 2*p i + (p i)^2 := by ring
    have plus : 0 < ∑ i, (p i)^2 := by
      have k : ∃ i, p i ≠ 0 := by
        by_contra! bad
        simp [bad] at psum
      obtain ⟨i,h⟩ := k
      exact sum_pos' (fun l _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero h⟩
    simp only [pv,one_mul,base,lv,one_pow,e,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,psum,sum_const,card_univ,card,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at f
    linarith only [f,plus]
  have e : (∑ i, (1-2*p i)*(A i ⬝ᵥ x)^2) ≤ ∑ i, ((A i ⬝ᵥ x)*(1-p i))^2 := by
    refine sum_le_sum fun i _ => ?_
    linarith only [sq_nonneg ((A i ⬝ᵥ x)*p i)]
  have t := mul_lt_mul_of_neg_left cp nx
  -- The spatial quadratic form is negative.
  linarith only [frame x,e,t]
