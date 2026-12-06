import AFTD.Prelude

/-!
# cv_sp_q_parallel

Topic: quantum_mechanics   Node: 1ba577660f6e

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-coordinate parallel-composition rule: for child Q-values q1, q2 and leaf parameter t, P(q1,q2,t) = max q1 q2 + q1*q2*(t/(1-t)).
-/

/-- Q-coordinate parallel-composition rule P(q1,q2,t). -/
noncomputable def cv_sp_q_parallel (q1 q2 t : ℝ) : ℝ := max q1 q2 + q1 * q2 * (t / (1 - t))
