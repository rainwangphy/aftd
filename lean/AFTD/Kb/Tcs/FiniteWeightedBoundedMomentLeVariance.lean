import AFTD.Prelude

/-!
# finite_weighted_bounded_moment_le_variance

Topic: online_algorithms   Node: 7ee3feeab77d

Provenance: helper lemma. Helper for the normal-moment and quadrature route to OP-3053.

For nonnegative finite weights and variables bounded in absolute value by one, every weighted moment of degree at least two has absolute value at most the weighted second moment.
-/

open Finset Filter Polynomial
open scoped Topology

theorem finite_weighted_bounded_moment_le_variance
    {Ω : Type*} [Fintype Ω] (w z : Ω → ℝ) (d : ℕ)
    (hw : ∀ ω, 0 ≤ w ω) (hz : ∀ ω, |z ω| ≤ 1) (hd : 2 ≤ d) :
    |∑ ω, w ω * (z ω)^d| ≤ ∑ ω, w ω * (z ω)^2 := by
  calc
    |∑ ω, w ω * (z ω)^d| ≤ ∑ ω, |w ω * (z ω)^d| := abs_sum_le_sum_abs ..
    _ ≤ ∑ ω, w ω * (z ω)^2 := by
      apply sum_le_sum
      intro ω _
      rw [abs_mul, abs_of_nonneg (hw ω), abs_pow]
      have h := pow_le_pow_of_le_one (abs_nonneg (z ω)) (hz ω) hd
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_left h (hw ω)
