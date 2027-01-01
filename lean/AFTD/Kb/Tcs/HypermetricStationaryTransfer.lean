import AFTD.Prelude

/-!
# hypermetric_stationary_transfer

Topic: combinatorics   Node: 95b3509832bb

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

Take symmetric hollow A, positive X and real L with columns summing to one and AL=X. Fix b with X·ᵦ=1, Xᵀ L·ᵦ=1 and row sums of L equal to 1−L·ᵦ. Suppose Aₖᵢ ∑ₗ Lᵢₗ/Xₖₗ=1 off the diagonal. Then Rᵢₖ=∑ₗ Lᵢₗ (Xₖₗ−Aᵢₖ)²/Xₖₗ has column sums one and fixes L·ᵦ.
-/

open Finset in
theorem hypermetric_stationary_transfer {I J : Type*} [Fintype I] [Fintype J]
    (A : I → I → ℝ) (X L : I → J → ℝ) (b : J)
    (aa : ∀ i, A i i = 0) (sym : ∀ i k, A i k = A k i)
    (hx : ∀ i l, 0 < X i l)
    (mass : ∀ l, ∑ i, L i l = 1)
    (rows : ∀ i, ∑ l, L i l = 1 - L i b)
    (mix : ∀ k l, ∑ i, A k i * L i l = X k l)
    (base : ∀ k, X k b = 1)
    (mean : ∀ l, ∑ k, X k l * L k b = 1)
    (dual : ∀ k i, k ≠ i → A k i * (∑ l, L i l / X k l) = 1) :
    let R := fun i k => ∑ l, L i l * ((X k l - A i k)^2 / X k l)
    (∀ k, ∑ i, R i k = 1) ∧ (∀ i, ∑ k, R i k * L k b = L i b) := by
  intro R
  have e (i k) : R i k = (∑ l, L i l * X k l) - (1-2*L i b) * A i k := by
    have f (l) : L i l * ((X k l - A i k)^2 / X k l) =
        L i l * X k l - (2 * A i k) * L i l + (A i k)^2 * (L i l / X k l) := by
      have := (hx k l).ne'
      field_simp
      ring
    have g : (A i k)^2 * (∑ l, L i l / X k l) = A i k := by
      by_cases h : k = i
      · simp [h,aa]
      rw [sym i k,sq,mul_assoc,dual k i h,mul_one]
    unfold R
    simp_rw [f]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,g,rows]
    ring
  constructor
  · intro k
    have tot : (∑ l, X k l) = (∑ i, A i k) - 1 := by
      calc
        _ = ∑ l, ∑ i, A k i * L i l := by simp_rw [mix]
        _ = _ := by
          rw [sum_comm]
          simp_rw [← mul_sum,rows,mul_sub,mul_one]
          rw [sum_sub_distrib,mix,base]
          simp_rw [fun i => sym k i]
    simp_rw [fun i => e i k]
    rw [sum_sub_distrib,sum_comm]
    simp only [← sum_mul,mass,one_mul]
    rw [tot]
    have mb : (∑ i, (1 - 2 * L i b) * A i k) = (∑ i, A i k) - 2 := by
      simp_rw [sub_mul,one_mul,mul_assoc (2:ℝ),fun i => mul_comm (L i b) (A i k),
        fun i => sym i k]
      rw [sum_sub_distrib,← mul_sum,mix,base,mul_one]
    rw [mb]
    ring
  · intro i
    simp_rw [e, fun k => sub_mul (∑ l, L i l * X k l) ((1-2*L i b) * A i k) (L k b)]
    rw [sum_sub_distrib]
    have mb : (∑ k, (1 - 2 * L i b) * A i k * L k b) = 1 - 2 * L i b := by
      simp_rw [mul_assoc (1-2*L i b)]
      rw [← mul_sum,mix,base,mul_one]
    rw [mb]
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,mean,mul_one]
    rw [rows]
    ring
