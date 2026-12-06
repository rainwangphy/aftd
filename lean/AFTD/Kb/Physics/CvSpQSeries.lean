import AFTD.Prelude

/-!
# cv_sp_q_series

Topic: quantum_mechanics   Node: d932f5247860

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-coordinate series-composition rule: for child Q-values q1, q2 and leaf parameter t, S(q1,q2,t) = q1*q2*t / (1 - t + t*q1 + t*q2).
-/

/-- Q-coordinate series-composition rule S(q1,q2,t). -/
noncomputable def cv_sp_q_series (q1 q2 t : ℝ) : ℝ := q1 * q2 * t / (1 - t + t * q1 + t * q2)
