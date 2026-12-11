import AFTD.Prelude
import AFTD.Kb.Tcs.NumericalSemigroup

/-!
# numerical_semigroup_top

Topic: elementary_number_theory   Node: c234a9a8256f

Provenance: formalization of a published result. Source: arXiv:2612.15621:214

The full numerical semigroup of all natural numbers, whose underlying additive submonoid is the top submonoid of ℕ.
-/

/-- The full numerical semigroup consisting of all natural numbers. -/
def numerical_semigroup_top : NumericalSemigroup where
  toAddSubmonoid := ⊤
  finite_compl := by simp
