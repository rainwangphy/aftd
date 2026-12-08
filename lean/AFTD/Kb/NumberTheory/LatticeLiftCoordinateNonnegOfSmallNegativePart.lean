import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# lattice_lift_coordinate_nonneg_of_small_negative_part

Topic: elementary_number_theory   Node: 33933de6e577

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1

When the total negative part of integer numerators is smaller than a positive denominator, every integral quotient of a bounded subsum is nonnegative.
-/

theorem lattice_lift_coordinate_nonneg_of_small_negative_part
    {ι : Type*} (S : Finset ι) (D k : ℤ) (hD : 0 < D) (x y t : ι → ℤ)
    (hy : ∀ i ∈ S, 0 ≤ y i ∧ y i ≤ x i)
    (hbudget : (∑ i ∈ S, x i * max (-t i) 0) < D)
    (heq : D*k = ∑ i ∈ S, y i*t i) : 0 ≤ k := by
  have H : -(∑ i ∈ S, y i*t i) ≤ ∑ i ∈ S, x i*max (-t i) 0 := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_left ..) (hy i hi).1).trans
      (mul_le_mul_of_nonneg_right (hy i hi).2 (le_max_right ..))
  by_contra! hk
  have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hD.le
  nlinarith
