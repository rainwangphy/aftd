import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor

/-!
# numerical_semigroup_elements_below_conductor

Topic: elementary_number_theory   Node: 897d27277830

Provenance: formalization of a published result. Source: arXiv:2612.15621:205

The number of elements of a numerical semigroup S strictly smaller than its conductor, defined as the cardinality of the intersection of S with the open interval [0, c(S)).
-/

/-- The number of elements L(S) of a numerical semigroup S strictly smaller than its conductor c(S). -/
noncomputable def numerical_semigroup_elements_below_conductor (S : NumericalSemigroup) : ℕ := ((S.toAddSubmonoid : Set ℕ) ∩ Set.Iio (numerical_semigroup_conductor S)).ncard
