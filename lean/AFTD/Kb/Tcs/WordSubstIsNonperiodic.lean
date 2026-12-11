import AFTD.Prelude
import AFTD.Kb.Tcs.WordSubstIsPeriodic

/-!
# word_subst_is_nonperiodic

Topic: combinatorics   Node: cd2681899a8c

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 2

A substitution h : V → FreeMonoid Sigma is nonperiodic if it is not periodic.
-/

/-- A substitution is nonperiodic if it is not periodic. -/
def word_subst_is_nonperiodic {V Sigma : Type*} (h : V → FreeMonoid Sigma) : Prop := ¬ word_subst_is_periodic h
