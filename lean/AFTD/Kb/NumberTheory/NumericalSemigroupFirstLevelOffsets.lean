import AFTD.Prelude
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators

/-!
# numerical_semigroup_first_level_offsets

Topic: elementary_number_theory   Node: e4bdfd64c554

Provenance: formalization of a published result. Source: arXiv:2612.31370 Section 4

For a numerical semigroup S with multiplicity m and conductor c, the set X of offsets consists of all strictly positive integers g such that m + g is a minimal generator of S below c.
-/

/-- The set X of offsets of minimal generators of S below the conductor c other than the multiplicity m. -/
def numerical_semigroup_first_level_offsets (S : NumericalSemigroup) : Set ℕ := {g : ℕ | 0 < g ∧
    numerical_semigroup_multiplicity S + g ∈ numerical_semigroup_minimal_generators S ∧
    numerical_semigroup_multiplicity S + g < numerical_semigroup_conductor S}
