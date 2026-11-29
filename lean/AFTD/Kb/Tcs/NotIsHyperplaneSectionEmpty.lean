import AFTD.Prelude
import AFTD.Kb.Tcs.IsHyperplaneSection
import AFTD.Kb.Tcs.TwoPowEqSuccIff

/-!
# not_is_hyperplane_section_empty

Topic: combinatorics   Node: feb79a39592d

Provenance: helper lemma. folklore

The empty finset of submodules is not a hyperplane section on (Fin 6 → ZMod 2).
-/

/-- Sanity lemma: the empty set is not a hyperplane section. -/
theorem not_is_hyperplane_section_empty : ¬ is_hyperplane_section ∅ := by first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff | (simp only [is_hyperplane_section] at *; first | exact two_pow_eq_succ_iff | (apply two_pow_eq_succ_iff <;> assumption) | (apply two_pow_eq_succ_iff <;> simp_all) | simpa using two_pow_eq_succ_iff)
