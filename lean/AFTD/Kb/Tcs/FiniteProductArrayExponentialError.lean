import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteProductArrayTotalVariationBound

/-!
# finite_product_array_exponential_error

Topic: online_algorithms   Node: 7e5ff0463483

Provenance: helper lemma. Dimension-free coefficient replacement step for OP-3053.

For nonnegative real C and delta and two finite product arrays, if each row difference is at most C times delta times a nonnegative mass, the masses sum to one, and each row maximum sum is at most the exponential of C times its mass, then the total absolute product difference is at most C times delta times exp(C).
-/

open Finset

theorem finite_product_array_exponential_error {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (p q : I → J → ℝ) (a : I → ℝ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ) (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hdiff : ∀ i, (∑ u, |p i u-q i u|) ≤ C*δ*a i)
    (hrow : ∀ i, (∑ u, max |p i u| |q i u|) ≤ Real.exp (C*a i)) :
    (∑ x : I → J, |(∏ i, p i (x i)) - ∏ i, q i (x i)|) ≤ C*δ*Real.exp C := by
  classical
  have row (i : I) : (∏ j ∈ univ.erase i, ∑ u, max |p j u| |q j u|) ≤ Real.exp C := by
    calc
      _ ≤ ∏ j ∈ univ.erase i, Real.exp (C*a j) := by
        apply prod_le_prod
        · intro j hj
          exact sum_nonneg (fun u _ => (abs_nonneg _).trans (le_max_left _ _))
        · intro j hj
          exact hrow j
      _ = Real.exp (∑ j ∈ univ.erase i, C*a j) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp C := by
        apply Real.exp_le_exp.mpr
        rw [← mul_sum]
        have ha' : (∑ j ∈ univ.erase i, a j) ≤ 1 := by
          calc
            _ ≤ ∑ j, a j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => ha j)
            _ = 1 := hsum
        nlinarith
  have term (i : I) :
      (∑ u, |p i u-q i u|) * (∏ j ∈ univ.erase i, ∑ u, max |p j u| |q j u|)
        ≤ (C*δ*Real.exp C)*a i := by
    have hfirst := hdiff i
    have hsecond := row i
    have hnonneg : 0 ≤ ∑ u, |p i u-q i u| := sum_nonneg (fun u _ => abs_nonneg _)
    have hexp : 0 ≤ Real.exp C := (Real.exp_pos C).le
    calc
      _ ≤ (∑ u, |p i u-q i u|) * Real.exp C := mul_le_mul_of_nonneg_left hsecond hnonneg
      _ ≤ (C*δ*a i) * Real.exp C := mul_le_mul_of_nonneg_right hfirst hexp
      _ = _ := by ring
  calc
    _ ≤ ∑ i, (∑ u, |p i u-q i u|) * ∏ j ∈ univ.erase i, ∑ u, max |p j u| |q j u| :=
      finite_product_array_total_variation_bound p q
    _ ≤ ∑ i, (C*δ*Real.exp C)*a i := sum_le_sum (fun i _ => term i)
    _ = C*δ*Real.exp C := by rw [← mul_sum, hsum, mul_one]
