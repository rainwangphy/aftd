import AFTD.Prelude

/-!
# iterated_three_wheel_recurrence_slack_pos

Topic: combinatorics   Node: c8b37110545c

Provenance: helper lemma. arXiv:2612.06072, proof of Lemma 2.2

For every real number $s$, the quadratic slack polynomial $17 + 51s + 972s^2$ is strictly positive.
-/

/-- Strict positivity of the recurrence slack quadratic 17 + 51s + 972s^2 for all real s. -/
theorem iterated_three_wheel_recurrence_slack_pos (s : ℝ) :
    0 < 17 + 51 * s + 972 * s ^ 2 := by
  nlinarith [sq_nonneg (1944 * s + 51)]
