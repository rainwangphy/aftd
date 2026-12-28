import AFTD.Prelude

/-!
# half_bundle_two_cost_rotation_estimate

Topic: fair_division   Node: 325484ccbee3

Provenance: helper lemma. OP-4146, IN-3199 campaign harvest. Trial estimates preceding the interleaving in two-costs.md. Experiment 85495.

For five unit jobs and two jobs of length five, mix the rotation estimates for a block of length five or ten, choosing the latter with probability p. The short-job estimate at rank seven is (1−p) min(1,7/5) + p min(1,7/10). The long-job estimate at rank one is p min(1,5/10)/2. If these estimates are at least c and c/7 respectively, then c is at most 35/41 and strictly below 6/7.
-/

theorem half_bundle_two_cost_rotation_estimate (p c : ℝ)
    (_hp : 0 ≤ p) (_hp' : p ≤ 1)
    (short : c ≤ (1-p)*min 1 (7/5) + p*min 1 (7/10))
    (long : c/7 ≤ (1-p)*0 + p*(min 1 (5/10))/2) :
    c ≤ 35/41 ∧ c < 6/7 := by
  norm_num [min_def] at short long
  constructor <;> linarith
