import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStationaryTensor

/-!
# hypermetric_stationary_column

Topic: combinatorics   Node: e0b020f39140

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

In the three Gram identities of the stationary tensor bound with s+1 rows of L, fix column j with AL strictly positive there and b=(LᵀAL)ⱼⱼ>0. If Cy=eⱼ and s yⱼ≥(s−1)b, all entries in column j of L are nonnegative.
-/

open Matrix Finset in
theorem hypermetric_stationary_column {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ) (L : Matrix I J ℝ)
    (sym : Aᵀ = A)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ⬝ᵥ A *ᵥ u ≤ 0)
    (hc : C.PosSemidef)
    (mass : ∀ j, ∑ i, L i j = 1)
    (p : ∀ i k, A i k * (L i ⬝ᵥ C *ᵥ L k) = 1 - if i = k then 1 else 0)
    (q : ∀ j l, (Lᵀ j ⬝ᵥ A *ᵥ Lᵀ l) * C j l = 1 + if j = l then 1 else 0)
    (r : ∀ i j, (A i ⬝ᵥ Lᵀ j) * (L i ⬝ᵥ C j) = 1)
    (s : ℕ) (card : Fintype.card I = s+1)
    (j : J) (y : J → ℝ) (hy : C *ᵥ y = Pi.single j 1)
    (hp : ∀ i, 0 < A i ⬝ᵥ Lᵀ j)
    (hj : 0 < Lᵀ j ⬝ᵥ A *ᵥ Lᵀ j)
    (large : ((s:ℝ)-1) * (Lᵀ j ⬝ᵥ A *ᵥ Lᵀ j) ≤ s * y j) :
    ∀ i, 0 ≤ L i j := by
  let a := fun i => (A i ⬝ᵥ Lᵀ j) * L i j
  let b := Lᵀ j ⬝ᵥ A *ᵥ Lᵀ j
  have sb : ∑ i, a i = b := by
    unfold a b
    rw [dotProduct_comm]
    rfl
  have t := hypermetric_stationary_tensor A C L sym ha hc mass p q r (Lᵀ j) y
  have right : (∑ k, ((Lᵀ k ⬝ᵥ A *ᵥ Lᵀ j) * (C k ⬝ᵥ y))^2) = b^2 := by
    have h (k) : C k ⬝ᵥ y = if k = j then 1 else 0 := by
      change (C *ᵥ y) k = _
      rw [hy,Pi.single_apply]
    simp [h,b]
  rw [right,hy] at t
  have tt : b*y j + (∑ i, (a i)^2) ≤ b^2 := by
    simpa [a,b] using t
  have up : (s:ℝ)*(∑ i, (a i)^2) ≤ b^2 := by
    change 0 < b at hj
    change ((s:ℝ)-1)*b ≤ s*y j at large
    linarith only [mul_le_mul_of_nonneg_left tt (Nat.cast_nonneg (α:=ℝ) s),
      mul_le_mul_of_nonneg_left large hj.le]
  intro i
  by_contra! h
  have hn : a i < 0 := mul_neg_of_pos_of_neg (hp i) h
  have lt : b < ∑ k ∈ univ.erase i, a k := by
    have e := add_sum_erase univ a (mem_univ i)
    linarith only [e,sb,hn]
  have ht : b^2 < (∑ k ∈ univ.erase i, a k)^2 :=
    pow_lt_pow_left₀ lt hj.le (by decide)
  have bd : (∑ k ∈ univ.erase i, a k)^2 ≤ (s:ℝ) * ∑ k ∈ univ.erase i, (a k)^2 := by
    simpa [card_erase_of_mem,card] using
      (sq_sum_le_card_mul_sum_sq (s := univ.erase i) (f := a))
  have le : (∑ k ∈ univ.erase i, (a k)^2) ≤ ∑ k, (a k)^2 :=
    sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun k _ _ => sq_nonneg _
  exact (ht.trans_le (bd.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)))).not_ge up
