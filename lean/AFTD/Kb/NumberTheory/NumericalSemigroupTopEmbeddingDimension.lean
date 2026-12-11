import AFTD.Prelude
import AFTD.Kb.NumberTheory.NumericalSemigroupTop
import AFTD.Kb.NumberTheory.NumericalSemigroupEmbeddingDimension
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators

/-!
# numerical_semigroup_top_embedding_dimension

Topic: elementary_number_theory   Node: cf351bb14d12

Provenance: helper lemma. arXiv:2612.15621 Lemma 2.1

The embedding dimension of the full numerical semigroup of all natural numbers is equal to 1.
-/

/-- The embedding dimension of the full numerical semigroup ℕ is 1. -/
theorem numerical_semigroup_top_embedding_dimension : numerical_semigroup_embedding_dimension numerical_semigroup_top = 1 := by
  have hgen : numerical_semigroup_minimal_generators numerical_semigroup_top = {1} := by
    dsimp [numerical_semigroup_minimal_generators, numerical_semigroup_top]
    ext x
    simp
    constructor
    · intro h
      rcases x with _ | _ | x
      · omega
      · rfl
      · exfalso
        have h1 := h.2 1 (x + 1) (by omega) (by omega)
        omega
    · rintro rfl
      refine ⟨by omega, ?_⟩
      intro y z hy hz
      omega
  rw [numerical_semigroup_embedding_dimension, hgen, Set.ncard_singleton]
