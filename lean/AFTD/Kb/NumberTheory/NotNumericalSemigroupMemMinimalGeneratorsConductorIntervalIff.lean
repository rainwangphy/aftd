import AFTD.Prelude
import AFTD.Kb.NumberTheory.NumericalSemigroupTopConductor
import AFTD.Kb.Tcs.NumericalSemigroupMultiplicity
import AFTD.Kb.Tcs.NumericalSemigroup
import AFTD.Kb.NumberTheory.NumericalSemigroupMinimalGenerators
import AFTD.Kb.NumberTheory.NumericalSemigroupTop
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor

/-!
# not_numerical_semigroup_mem_minimal_generators_conductor_interval_iff

Topic: elementary_number_theory   Node: 2bc92094ea6c

Provenance: original. Related work: refutes `numerical_semigroup_mem_minimal_generators_conductor_interval_iff`

The statement `numerical_semigroup_mem_minimal_generators_conductor_interval_iff` is false: The theorem fails at the edge case z = c = 0, which occurs for the full numerical semigroup S = numerical_semigroup_top. Indeed conductor(top)=0 and multiplicity(top)=1, so z=0 lies in [0,1). The minimal-generator set by definition requires 0 < z, so 0 is not a minimal generator. On the other hand, 0 cannot be written as a sum of two strictly positive natural numbers, so the right-hand side (`0` is not such a sum) is true. Thus the claimed iff is false for S = top and z = 0. The missing hypothesis c > 0 (or z > 0) would exclude this counterexample.
-/

theorem not_numerical_semigroup_mem_minimal_generators_conductor_interval_iff : ¬ (∀ (S : NumericalSemigroup) (z : ℕ)
    (hz : z ∈ Set.Ico (numerical_semigroup_conductor S)
      (numerical_semigroup_conductor S + numerical_semigroup_multiplicity S)), z ∈ numerical_semigroup_minimal_generators S ↔
      z ∉ {x ∈ Set.Ico (numerical_semigroup_conductor S)
        (numerical_semigroup_conductor S + numerical_semigroup_multiplicity S) |
        ∃ s₁ ∈ (S.toAddSubmonoid : Set ℕ), ∃ s₂ ∈ (S.toAddSubmonoid : Set ℕ),
          0 < s₁ ∧ 0 < s₂ ∧ x = s₁ + s₂}) := by
  intro h
  have hm : 0 < numerical_semigroup_multiplicity numerical_semigroup_top := by
    unfold numerical_semigroup_multiplicity
    have hs : sInf {x | x ∈ ↑numerical_semigroup_top.toAddSubmonoid ∧ 0 < x} ∈
        {x | x ∈ ↑numerical_semigroup_top.toAddSubmonoid ∧ 0 < x} := by
      apply Nat.sInf_mem
      exact ⟨1, by simp [numerical_semigroup_top], Nat.one_pos⟩
    exact hs.2
  have hz0 : (0 : ℕ) ∈ Set.Ico (numerical_semigroup_conductor numerical_semigroup_top)
      (numerical_semigroup_conductor numerical_semigroup_top +
        numerical_semigroup_multiplicity numerical_semigroup_top) := by
    simp [numerical_semigroup_top_conductor, hm]
  have h0 := h numerical_semigroup_top 0 hz0
  have hnot : (0 : ℕ) ∉ {x ∈ Set.Ico (numerical_semigroup_conductor numerical_semigroup_top)
      (numerical_semigroup_conductor numerical_semigroup_top +
        numerical_semigroup_multiplicity numerical_semigroup_top) |
      ∃ s₁ ∈ (numerical_semigroup_top.toAddSubmonoid : Set ℕ),
        ∃ s₂ ∈ (numerical_semigroup_top.toAddSubmonoid : Set ℕ),
          0 < s₁ ∧ 0 < s₂ ∧ x = s₁ + s₂} := by
    rintro ⟨_, s₁, _, s₂, _, hp₁, hp₂, hsum⟩
    omega
  have hmem := h0.mpr hnot
  unfold numerical_semigroup_minimal_generators at hmem
  rcases hmem with ⟨_, hp, _⟩
  omega
