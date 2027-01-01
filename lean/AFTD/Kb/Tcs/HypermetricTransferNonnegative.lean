import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricTransferSpectralGap
import AFTD.Kb.Tcs.HypermetricTransferSignUnique

/-!
# hypermetric_transfer_nonnegative

Topic: combinatorics   Node: 821afca3b71c

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Under the hypotheses of the transfer gap inequality, assume A is strictly negative on nonzero zero-sum vectors. If Rᵢₖ=∑ₗ Lᵢₗ(AL)ₖₗ−(1−2pᵢ)Aᵢₖ has column sums one, fixes p and is nonnegative off diagonal, then p is entrywise nonnegative.
-/

open Matrix Finset in
theorem hypermetric_transfer_nonnegative {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℝ) (C : Matrix J J ℝ) (L : Matrix I J ℝ)
    (sym : Aᵀ = A)
    (ha : ∀ u : I → ℝ, (∑ i, u i) = 0 → u ⬝ᵥ A *ᵥ u ≤ 0)
    (hc : C.PosSemidef)
    (mass : ∀ j, ∑ i, L i j = 1)
    (pp : ∀ i k, A i k * (L i ⬝ᵥ C *ᵥ L k) = 1 - if i = k then 1 else 0)
    (qq : ∀ j l, (Lᵀ j ⬝ᵥ A *ᵥ Lᵀ l) * C j l = 1 + if j = l then 1 else 0)
    (r : ∀ i j, (A i ⬝ᵥ Lᵀ j) * (L i ⬝ᵥ C j) = 1)
    (strict : ∀ x : I → ℝ, (∑ i, x i) = 0 → x ≠ 0 → x ⬝ᵥ A *ᵥ x < 0)
    (p : I → ℝ) (psum : ∑ i, p i = 1)
    (rows : ∀ i, ∑ l, L i l = 1 - p i)
    (base : ∀ i, A i ⬝ᵥ p = 1)
    (card : Fintype.card I = Fintype.card J + 1)
    (y : J → ℝ) (cy : ∀ j, C j ⬝ᵥ y = 1)
    (R : I → I → ℝ)
    (form : ∀ i k, R i k = (∑ l, L i l * (A k ⬝ᵥ Lᵀ l)) - (1-2*p i)*A i k)
    (col : ∀ k, ∑ i, R i k = 1)
    (fix : ∀ i, ∑ k, R i k * p k = p i)
    (pos : ∀ i k, i ≠ k → 0 ≤ R i k) :
    ∀ i, 0 ≤ p i := by
  apply hypermetric_transfer_sign_unique R p col psum fix pos
  intro x zero eq
  by_contra ne
  have bad := hypermetric_transfer_spectral_gap A C L sym ha hc mass pp qq r p psum rows base
    card y cy x (strict x zero ne)
  have e (l) : (∑ k, (A k ⬝ᵥ Lᵀ l) * x k) = Lᵀ l ⬝ᵥ A *ᵥ x := by
    change (A *ᵥ Lᵀ l) ⬝ᵥ x = _
    rw [dotProduct_mulVec,← mulVec_transpose,sym]
  have t (i) : x i = (∑ l, L i l * (Lᵀ l ⬝ᵥ A *ᵥ x)) - (1-2*p i)*(A i ⬝ᵥ x) := by
    calc
      _ = ∑ k, R i k * x k := (eq i).symm
      _ = _ := by
        have t1 (k) : R i k * x k =
            (∑ l, L i l * ((A k ⬝ᵥ Lᵀ l) * x k)) - (1-2*p i) * (A i k * x k) := by
          rw [form,sub_mul,sum_mul,mul_assoc (1-2*p i)]
          simp only [mul_assoc]
        simp_rw [t1]
        rw [sum_sub_distrib,sum_comm]
        simp_rw [← mul_sum,e]
        rfl
  have z : x ⬝ᵥ A *ᵥ x = (∑ j, (Lᵀ j ⬝ᵥ A *ᵥ x)^2) -
      ∑ i, (1-2*p i)*(A i ⬝ᵥ x)^2 := by
    change (∑ i, x i * (A i ⬝ᵥ x)) = _
    calc
      _ = ∑ i, ((∑ l, L i l * (Lᵀ l ⬝ᵥ A *ᵥ x)) * (A i ⬝ᵥ x) -
          (1-2*p i)*(A i ⬝ᵥ x)^2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [t i]
        ring
      _ = _ := by
        rw [sum_sub_distrib]
        congr 1
        simp only [sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sq]
        conv_rhs => lhs; change ∑ i, L i j * (A i ⬝ᵥ x)
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        ring
  exact bad.ne z
