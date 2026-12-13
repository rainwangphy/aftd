import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonTaylorWeight

/-!
# poisson_taylor_weight_eq_partial_exp

Topic: online_algorithms   Node: 470d6c227e27

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

For j < t the Taylor weight equals a^j/j! times the partial exponential sum of −a with the first t−j terms.
-/

open Finset
set_option maxHeartbeats 1200000

/-- Closed form of the Taylor weight as a^j/j! times a partial sum of exp(−a). -/
theorem poisson_taylor_weight_eq_partial_exp (t j : ℕ) (a : ℝ) (hj : j < t) :
    poisson_taylor_weight t a j
      = a ^ j / (j.factorial : ℝ) * ∑ r ∈ Finset.range (t - j), (-a) ^ r / (r.factorial : ℝ) := by
  have eq : Icc j (t-1) = Ico j t := by ext i; simp; omega
  unfold poisson_taylor_weight
  rw [eq, sum_Ico_eq_sum_range, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [Nat.add_sub_cancel_left, Nat.cast_add_choose, pow_add, neg_eq_neg_one_mul a, mul_pow]
  have hp : (0:ℝ) < (j+r).factorial := by positivity
  field_simp
