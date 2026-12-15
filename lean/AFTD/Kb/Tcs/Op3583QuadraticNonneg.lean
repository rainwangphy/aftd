import AFTD.Prelude

/-!
# op3583_quadratic_nonneg

Topic: combinatorics   Node: 1ae385c92c2e

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

A real quadratic with positive leading coefficient and nonpositive discriminant is nonnegative everywhere.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_quadratic_nonneg {a b c : ℝ} (ha : 0 < a) (h : 0 ≤ 4*a*c-b^2) (x : ℝ) :
    0 ≤ c+b*x+a*x^2 := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 4*a by positivity)
  linear_combination h + sq_nonneg (2*a*x+b)
