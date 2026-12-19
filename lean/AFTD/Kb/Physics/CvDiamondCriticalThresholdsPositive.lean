import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvDiamondExponentialToleranceLower

/-!
# cv_diamond_critical_thresholds_positive

Topic: quantum_mechanics   Node: 36f97aaf62a8

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Eventually as the real t tends to zero from above, both cv_diamond_density_threshold t and cv_diamond_quality_threshold t are strictly positive.
-/

open Filter Topology in
theorem cv_diamond_critical_thresholds_positive :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < cv_diamond_density_threshold t ∧
      0 < cv_diamond_quality_threshold t := by
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with t ht
  obtain ⟨N,hN⟩ := exists_nat_gt (51/t)
  obtain ⟨hd,h1,h2⟩ := cv_diamond_exponential_tolerance_lower ht N hN.le
  exact ⟨hd.trans_le h1,hd.trans_le h2⟩
