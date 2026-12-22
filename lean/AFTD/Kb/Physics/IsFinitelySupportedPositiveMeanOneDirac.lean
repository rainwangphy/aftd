import AFTD.Prelude
import AFTD.Kb.Physics.IsFinitelySupportedPositiveMeanOne

/-!
# is_finitely_supported_positive_mean_one_dirac

Topic: quantum_mechanics   Node: 90751a1c1a3d

Provenance: original. Related work: arXiv:2612.01750

The Dirac delta measure at 1 satisfies is_finitely_supported_positive_mean_one (MeasureTheory.Measure.dirac (1 : ℝ)).
-/

/-- The Dirac measure at 1 is a positive finitely supported probability measure with mean one. -/
theorem is_finitely_supported_positive_mean_one_dirac :
    is_finitely_supported_positive_mean_one (MeasureTheory.Measure.dirac (1 : ℝ)) := by
  refine ⟨by infer_instance, ?_, ?_⟩
  · refine ⟨({1} : Finset ℝ), ?_, ?_⟩
    · intro y hy
      simp only [Finset.mem_singleton] at hy
      subst hy
      norm_num
    · simp
  · rw [MeasureTheory.integral_dirac]
