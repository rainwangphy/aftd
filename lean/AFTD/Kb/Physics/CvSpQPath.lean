import AFTD.Prelude

/-!
# cv_sp_q_path

Topic: quantum_mechanics   Node: c7ef837a2a05

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-value of the j-leaf series path: cv_sp_q_path j t = t^(j-1)*(1-t)/(1 - t^j).
-/

/-- Q-value of the j-leaf series path sp_path j. -/
noncomputable def cv_sp_q_path (j : ℕ) (t : ℝ) : ℝ := t ^ (j - 1) * (1 - t) / (1 - t ^ j)
