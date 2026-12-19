import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold

/-!
# cv_diamond_critical_thresholds_vanish

Topic: quantum_mechanics   Node: 8c7e41a7f53f

Provenance: helper lemma. Helper for OP-3953 on critical leakage in the random diamond recursion, using the continuous-variable parallel rule from arXiv:2612.01750.

Both cv_diamond_density_threshold t and cv_diamond_quality_threshold t tend to zero as t tends to zero from above.
-/

open Filter Topology in
theorem cv_diamond_critical_thresholds_vanish :
    Tendsto cv_diamond_density_threshold (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto cv_diamond_quality_threshold (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have bounds : ∀ᶠ t in 𝓝[>] (0:ℝ),
      0 ≤ cv_diamond_density_threshold t ∧ cv_diamond_density_threshold t ≤ t ∧
      0 ≤ cv_diamond_quality_threshold t ∧ cv_diamond_quality_threshold t ≤ t := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with t ht
    obtain ⟨a,b,c,d⟩ := cv_diamond_critical_threshold_upper t ht
    have hp := DiamondLeak.golden
    refine ⟨a,b.trans ?_,c,d.trans ?_⟩
    · rw [div_le_iff₀ (by linarith [ht.2] : 0 < 1-t),mul_comm t]
      apply mul_le_mul_of_nonneg_right _ ht.1.le
      change 1-DiamondLeak.p ≤ 1-t
      linarith [ht.2,hp.2.1]
    · have u : DiamondLeak.p ≤ 1 := by linarith [hp.2.2]
      exact (mul_le_mul_of_nonneg_right u ht.1.le).trans (one_mul t).le
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (bounds.mono fun _ hx => hx.1) (bounds.mono fun _ hx => hx.2.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (bounds.mono fun _ hx => hx.2.2.1) (bounds.mono fun _ hx => hx.2.2.2)⟩
