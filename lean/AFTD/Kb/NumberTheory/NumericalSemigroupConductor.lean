import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup

/-!
# numerical_semigroup_conductor

Topic: elementary_number_theory   Node: b0bccab32632

Provenance: formalization of a published result. Source: arXiv:2612.15621:204

The conductor of a numerical semigroup S is the smallest natural number c such that every natural number greater than or equal to c belongs to S.
-/

/-- The conductor c(S) of a numerical semigroup S is the least natural number c such that all n ≥ c belong to S. -/
noncomputable def numerical_semigroup_conductor (S : NumericalSemigroup) : ℕ := sInf {c : ℕ | ∀ n ≥ c, n ∈ (S.toAddSubmonoid : Set ℕ)}
