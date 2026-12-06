import AFTD.Prelude
import AFTD.Kb.Physics.CvSpQSeries
import AFTD.Kb.Physics.CvSpQBundle

/-!
# cv_sp_q_lower

Topic: quantum_mechanics   Node: 4bd6fcff0733

Provenance: helper lemma. step towards cv_sp_hierarchy_sharp_threshold_extremizers

The Q-value of the lower extremal tree series(bundle(n/2), bundle((n+1)/2)): cv_sp_q_lower n t = S(bundle(n/2), bundle((n+1)/2), t).
-/

/-- Q-value of the lower extremal tree (series of balanced parallel bundles). -/
noncomputable def cv_sp_q_lower (n : ℕ) (t : ℝ) : ℝ := cv_sp_q_series (cv_sp_q_bundle (n / 2) t) (cv_sp_q_bundle ((n + 1) / 2) t) t
