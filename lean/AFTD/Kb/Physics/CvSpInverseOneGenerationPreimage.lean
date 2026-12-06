import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput
import AFTD.Kb.Physics.CvSpEvalStrictMonoOnUnit

/-!
# cv_sp_inverse_one_generation_preimage

Topic: quantum_mechanics   Node: 33b6cf45884b

Provenance: helper lemma. Inverse-orbit reconstruction for OP-3076

For an input in the closed unit interval, the infimum-defined one-generation inverse window of its output equals that input.
-/

open Set

theorem cv_sp_inverse_one_generation_preimage (H : SeriesParallelTree) (y x : ℝ)
    (hx : x∈Icc (0:ℝ) 1) (hxy : cv_eval H x=y) :
    cv_sp_inverse_window_input H 1 y=x := by
  unfold cv_sp_inverse_window_input
  apply IsLeast.csInf_eq
  constructor
  · simp only [mem_setOf_eq,Function.iterate_one, id_eq]
    exact ⟨hx,le_of_eq hxy.symm⟩
  · intro z hz
    simp only [mem_setOf_eq,Function.iterate_one,id_eq] at hz
    by_contra hn
    have hzx : z<x := lt_of_not_ge hn
    have := cv_sp_eval_strict_mono_on_unit H hz.1 hx hzx
    linarith [hz.2]
