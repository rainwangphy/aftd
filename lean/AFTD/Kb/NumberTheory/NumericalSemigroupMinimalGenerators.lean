import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup

/-!
# numerical_semigroup_minimal_generators

Topic: elementary_number_theory   Node: 073af2b609e7

Provenance: formalization of a published result. Source: arXiv:2612.15621:219

The set of minimal generators of a numerical semigroup S consists of all strictly positive elements of S that cannot be expressed as the sum of two strictly positive elements of S.
-/

/-- The set of minimal generators of a numerical semigroup S, consisting of positive elements that cannot be written as a sum of two positive elements of S. -/
noncomputable def numerical_semigroup_minimal_generators (S : NumericalSemigroup) : Set ℕ := {x ∈ (S.toAddSubmonoid : Set ℕ) | 0 < x ∧ ∀ y ∈ (S.toAddSubmonoid : Set ℕ), ∀ z ∈ (S.toAddSubmonoid : Set ℕ), 0 < y → 0 < z → x ≠ y + z}
