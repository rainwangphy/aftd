import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators
import AFTD.Kb.NumberTheory.NumericalSemigroupElementsBelowConductor

/-!
# numerical_semigroup_w_zero

Topic: elementary_number_theory   Node: 243956b4955a

Provenance: formalization of a published result. Source: arXiv:2612.31370 Section 2

The invariant W₀(S) of a numerical semigroup S is defined as |P ∩ L| * |L| - q * |D_q| + ρ, where q is the depth of S, ρ = q*m - c, P ∩ L is the set of minimal generators strictly below c, and D_q is the set of elements in [c, c+m) that are sums of two positive elements of S.
-/

/-- The invariant W₀(S) of a numerical semigroup S. -/
noncomputable def numerical_semigroup_w_zero (S : NumericalSemigroup) : ℤ := let m := numerical_semigroup_multiplicity S
  let c := numerical_semigroup_conductor S
  let q := (c + m - 1) / m
  let ρ : ℤ := (q * m : ℤ) - (c : ℤ)
  let P_L := numerical_semigroup_minimal_generators S ∩ Set.Iio c
  let D_q := {z ∈ Set.Ico c (c + m) | ∃ s₁ ∈ (S.toAddSubmonoid : Set ℕ), ∃ s₂ ∈ (S.toAddSubmonoid : Set ℕ), 0 < s₁ ∧ 0 < s₂ ∧ z = s₁ + s₂}
  (P_L.ncard : ℤ) * (numerical_semigroup_elements_below_conductor S : ℤ) - (q : ℤ) * (D_q.ncard : ℤ) + ρ
