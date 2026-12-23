import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.NumberTheory.NumericalSemigroupTop
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupTopConductor

/-!
# not_numerical_semigroup_minimal_generators_lt_conductor_add_multiplicity

Topic: elementary_number_theory   Node: 0795f0e3bbee

Provenance: original. Related work: refutes `numerical_semigroup_minimal_generators_lt_conductor_add_multiplicity`

The statement `numerical_semigroup_minimal_generators_lt_conductor_add_multiplicity` is false: The statement is false for the full numerical semigroup S = numerical_semigroup_top (the additive submonoid of all natural numbers). For this semigroup, the conductor is c = 0 (as proved in `numerical_semigroup_top_conductor`) and the multiplicity is m = 1 (the smallest strictly positive element of ℕ). The unique minimal generator is z = 1 (as established in `numerical_semigroup_top_embedding_dimension`). The conclusion z < c + m evaluates to 1 < 0 + 1 = 1, which is false. In the literature, numerical semigroups typically require S ≠ ℕ (or c > 0), under which the theorem does hold.
-/

theorem not_numerical_semigroup_minimal_generators_lt_conductor_add_multiplicity : ¬ (∀ (S : NumericalSemigroup) (z : ℕ)
    (hz : z ∈ numerical_semigroup_minimal_generators S), z < numerical_semigroup_conductor S + numerical_semigroup_multiplicity S) := by
  intro h
  have hz : 1 ∈ numerical_semigroup_minimal_generators numerical_semigroup_top := by
    dsimp [numerical_semigroup_minimal_generators, numerical_semigroup_top]
    refine ⟨by trivial, by omega, ?_⟩
    intro y hy z hz hyz
    omega
  have hc : numerical_semigroup_conductor numerical_semigroup_top = 0 :=
    numerical_semigroup_top_conductor
  have hm : numerical_semigroup_multiplicity numerical_semigroup_top = 1 := by
    dsimp [numerical_semigroup_multiplicity, numerical_semigroup_top]
    have : {x | x ∈ (Set.univ : Set ℕ) ∧ 0 < x} = Set.Ici 1 := by
      ext x
      simp
      omega
    rw [this]
    exact csInf_Ici
  have hlt := h numerical_semigroup_top 1 hz
  rw [hc, hm] at hlt
  omega
