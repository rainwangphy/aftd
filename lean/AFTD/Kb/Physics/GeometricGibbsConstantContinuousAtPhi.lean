import AFTD.Prelude
import AFTD.Kb.Physics.GeometricGibbsGoldenRatio

/-!
# geometric_gibbs_constant_continuous_at_phi

Topic: quantum_mechanics   Node: e7c2c00ed48a

Provenance: helper lemma. arXiv:2610.35433

At phi = (sqrt(5) - 1) / 2, the branches phi * (1 - phi) and (1 - phi) / (1 + phi) are equal.
-/

/-- The two branches of C(q) match at the golden ratio conjugate phi. -/
theorem geometric_gibbs_constant_continuous_at_phi : geometric_gibbs_golden_ratio * (1 - geometric_gibbs_golden_ratio) = (1 - geometric_gibbs_golden_ratio) / (1 + geometric_gibbs_golden_ratio) := by
  have hb : 1 + geometric_gibbs_golden_ratio ≠ 0 := by
    unfold geometric_gibbs_golden_ratio
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    linarith
  rw [eq_div_iff hb]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold geometric_gibbs_golden_ratio
  linear_combination (3 / 8 - Real.sqrt 5 / 8) * h5
