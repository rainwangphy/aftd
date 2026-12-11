import AFTD.Prelude

/-!
# word_subst_solves

Topic: combinatorics   Node: cba86c4c51f7

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 2

A substitution h : V → FreeMonoid Sigma solves a word equation (L, R) if the homomorphic extension of h maps L and R to the same word.
-/

/-- A substitution h solves a word equation (L, R) if its homomorphic extension maps L and R to equal words. -/
def word_subst_solves {V Sigma : Type*} (h : V → FreeMonoid Sigma) (E : FreeMonoid V × FreeMonoid V) : Prop := FreeMonoid.lift h E.1 = FreeMonoid.lift h E.2
