import AFTD.Prelude

/-!
# poisson_scaled_factorial_convolution

Topic: online_algorithms   Node: 54d6827a5ebd

Provenance: helper lemma. OP-3532, finite selector direction of prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For real x,y and a natural order r the convolution of the scaled powers x^j/j! and y^j/j! at r is (x+y)^r/r!.
-/

open Finset
set_option maxHeartbeats 2000000

theorem poisson_scaled_factorial_convolution (x y : ℝ) (r : ℕ) :
    ∑ j ∈ range (r+1), (x^j/(j.factorial:ℝ)) * (y^(r-j)/((r-j).factorial:ℝ)) =
      (x+y)^r/r.factorial := by
  rw [add_pow, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.cast_choose ℝ (show j ≤ r by simpa using hj)]
  have h : (0:ℝ) < r.factorial := by positivity
  field_simp
