import AFTD.Prelude
import AFTD.Kb.Physics.CvSpQParallel
import AFTD.Kb.Physics.CvSpQPath

/-!
# cv_sp_q_upper

Topic: quantum_mechanics   Node: 22f2fa8985b6

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-value of the upper extremal tree parallel(path(n/2), path((n+1)/2)): cv_sp_q_upper n t = P(path(n/2), path((n+1)/2), t).
-/

/-- Q-value of the upper extremal tree (parallel of balanced paths). -/
noncomputable def cv_sp_q_upper (n : ℕ) (t : ℝ) : ℝ := cv_sp_q_parallel (cv_sp_q_path (n / 2) t) (cv_sp_q_path ((n + 1) / 2) t) t
