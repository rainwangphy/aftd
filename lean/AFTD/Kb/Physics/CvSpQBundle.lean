import AFTD.Prelude

/-!
# cv_sp_q_bundle

Topic: quantum_mechanics   Node: 106e8b0fdc54

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-value of the j-leaf parallel bundle: cv_sp_q_bundle j t = 1 / (1 - t)^(j-1).
-/

/-- Q-value of the j-leaf parallel bundle sp_parallel_bundle j. -/
noncomputable def cv_sp_q_bundle (j : ℕ) (t : ℝ) : ℝ := 1 / (1 - t) ^ (j - 1)
