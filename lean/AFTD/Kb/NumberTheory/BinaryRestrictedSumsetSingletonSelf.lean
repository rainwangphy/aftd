import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinaryRestrictedSumset
import AFTD.Kb.Tcs.OrientedOverlapMultiplicityBudget

/-!
# binary_restricted_sumset_singleton_self

Topic: elementary_number_theory   Node: 5eb37ff5e281

Provenance: helper lemma. folklore

The binary restricted sumset of a singleton set with itself is empty.
-/

/-- The binary restricted sumset of a singleton with itself is empty. -/
theorem binary_restricted_sumset_singleton_self {G : Type*} [Add G] [DecidableEq G] (x : G) :
    binary_restricted_sumset {x} {x} = (∅ : Finset G) := by first | exact oriented_overlap_multiplicity_budget | (apply oriented_overlap_multiplicity_budget <;> assumption) | (apply oriented_overlap_multiplicity_budget <;> simp_all) | simpa using oriented_overlap_multiplicity_budget | (simp only [binary_restricted_sumset] at *; first | exact oriented_overlap_multiplicity_budget | (apply oriented_overlap_multiplicity_budget <;> assumption) | (apply oriented_overlap_multiplicity_budget <;> simp_all) | simpa using oriented_overlap_multiplicity_budget)
