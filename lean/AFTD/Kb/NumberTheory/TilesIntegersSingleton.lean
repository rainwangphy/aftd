import AFTD.Prelude
import AFTD.Kb.NumberTheory.TilesIntegers

/-!
# tiles_integers_singleton

Topic: elementary_number_theory   Node: a8a413d1f923

Provenance: helper lemma. arXiv:2612.28014 Section 1

Every singleton subset {z} of the integers tiles ℤ by translation with complement ℤ.
-/

/-- Every singleton subset of ℤ tiles ℤ by translation. -/
theorem tiles_integers_singleton (z : ℤ) : tiles_integers {z} := by
  refine ⟨Set.univ, ?_⟩
  intro x
  refine ⟨z, ?_, ?_⟩
  · simp
  · intro a ha
    simpa using ha.1
