import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricCouplingLogBound

/-!
# hypermetric_barycentric_bound

Topic: combinatorics   Node: 56ffc696d4cc

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For finite index sets, take symmetric arrays A,B, with A zero on the diagonal and positive elsewhere, and B positive. Let X be strictly positive and L nonnegative with AL=X and ∑ₗ Lᵢₗ/Bⱼₗ=1/Xᵢⱼ. Suppose Aᵢₖ∑ⱼ Lₖⱼ/Xᵢⱼ=1 for i≠k and ∑ᵢ Xᵢⱼ Lᵢₗ=(1+δⱼₗ)Bⱼₗ. Then the ordered sum of log Aᵢₖ over i≠k plus ∑ⱼₗ(1+δⱼₗ)log Bⱼₗ is at most twice ∑ᵢⱼ log Xᵢⱼ.
-/

open Finset in
theorem hypermetric_barycentric_bound {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : I → I → ℝ) (B : J → J → ℝ) (X : I → J → ℝ)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (hb : ∀ j l, 0 < B j l) (hx : ∀ i j, 0 < X i j)
    (aa : ∀ i, A i i = 0) (asym : ∀ i k, A i k = A k i) (bsym : ∀ j l, B j l = B l j)
    (L : I → J → ℝ) (pos : ∀ i j, 0 ≤ L i j)
    (mix : ∀ i j, ∑ k, A i k * L k j = X i j)
    (dual : ∀ i j, ∑ l, L i l / B j l = 1 / X i j)
    (p : ∀ i k, i ≠ k → A i k * (∑ j, L k j / X i j) = 1)
    (q : ∀ j l, (∑ i, X i j * L i l) / B j l = if j = l then 2 else 1) :
    (∑ i, ∑ k, if i = k then 0 else Real.log (A i k)) +
      (∑ j, ∑ l, (if j = l then 2 else 1) * Real.log (B j l)) ≤
      2 * ∑ i, ∑ j, Real.log (X i j) := by
  let G := fun i k j l => A i k * L k j * L i l / B j l
  have gs (i k : I) (j l : J) : G i k j l = G k i l j := by
    unfold G
    rw [asym i k, bsym j l]
    ring
  have marginal (i k : I) (j : J) : (∑ l, G i k j l) = A i k * (L k j / X i j) := by
    simp only [G, mul_div_assoc, ← mul_sum]
    rw [dual]
    ring
  have xsum (i : I) (j : J) : (∑ k, ∑ l, G i k j l) = 1 := by
    simp_rw [marginal, ← mul_div_assoc, ← sum_div, mix]
    exact div_self (hx i j).ne'
  refine hypermetric_coupling_log_bound A B X ha hb hx G ?_ ?_ ?_ xsum ?_ ?_
  · intro i k j l
    have a : 0 ≤ A i k := by
      by_cases e : i = k
      · rw [e,aa]
      · exact (ha i k e).le
    exact div_nonneg (mul_nonneg (mul_nonneg a (pos _ _)) (pos _ _)) (hb _ _).le
  · intro i k
    simp_rw [marginal,← mul_sum]
    split
    · rename_i e
      rw [e,aa,zero_mul]
    · exact p i k ‹_›
  · intro j l
    simp only [G,← sum_div,← sum_mul,mix,q]
  · intro k l
    simp_rw [fun i j => gs i k j l]
    exact xsum k l
  · refine sum_le_sum fun i _ => sum_le_sum fun k _ => le_of_eq ?_
    have fac (j l : J) :
        G i k j l * (A i k * B j l / (X i j * X k l)) =
        (A i k * (L k j / X i j)) * (A k i * (L i l / X k l)) := by
      have b := (hb j l).ne'
      have x := (hx i j).ne'
      have y := (hx k l).ne'
      unfold G
      rw [asym k i]
      field_simp
    simp_rw [fac, ← mul_sum, ← sum_mul, ← mul_sum]
    by_cases e : i = k
    · simp [e,aa]
    · rw [p i k e,p k i (Ne.symm e),if_neg e,one_mul]
