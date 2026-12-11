import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators

/-!
# numerical_semigroup_embedding_dimension

Topic: elementary_number_theory   Node: f63e7ad1e68e

Provenance: formalization of a published result. Source: arXiv:2612.15621:223

The embedding dimension of a numerical semigroup S is the cardinality of its set of minimal generators.
-/

/-- The embedding dimension e(S) of a numerical semigroup S is the cardinality of its set of minimal generators. -/
noncomputable def numerical_semigroup_embedding_dimension (S : NumericalSemigroup) : ℕ := (numerical_semigroup_minimal_generators S).ncard
