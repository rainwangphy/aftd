import AFTD.Prelude
import AFTD.Kb.NumberTheory.NumericalSemigroupTop
import AFTD.Kb.NumberTheory.NumericalSemigroupConductor
import AFTD.Kb.Tcs.NumericalSemigroup

/-!
# numerical_semigroup_top_conductor

Topic: elementary_number_theory   Node: d58e43372cf8

Provenance: helper lemma. arXiv:2612.15621 Lemma 2.1

The conductor of the full numerical semigroup of all natural numbers is equal to 0.
-/

/-- The conductor of the full numerical semigroup ℕ is 0. -/
theorem numerical_semigroup_top_conductor : numerical_semigroup_conductor numerical_semigroup_top = 0 := by
  dsimp [numerical_semigroup_conductor]
  rw [Nat.sInf_eq_zero]
  left
  simp [numerical_semigroup_top]
