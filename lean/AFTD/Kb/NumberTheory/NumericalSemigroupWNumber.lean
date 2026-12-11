import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupEmbeddingDimension
import AFTD.Kb.NumberTheory.NumericalSemigroupElementsBelowConductor
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor

/-!
# numerical_semigroup_w_number

Topic: elementary_number_theory   Node: aa525a40b90b

Provenance: formalization of a published result. Source: arXiv:2612.15621:246

The invariant W(S) of a numerical semigroup S is the integer e(S) * L(S) - c(S), where e(S) is the embedding dimension, L(S) is the number of elements below the conductor, and c(S) is the conductor.
-/

/-- The invariant W(S) of a numerical semigroup S is defined as e(S) * L(S) - c(S). -/
noncomputable def numerical_semigroup_w_number (S : NumericalSemigroup) : ℤ := (numerical_semigroup_embedding_dimension S : ℤ) * (numerical_semigroup_elements_below_conductor S : ℤ) - (numerical_semigroup_conductor S : ℤ)
