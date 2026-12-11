import AFTD.Prelude

/-!
# word_subst_is_nonerasing

Topic: combinatorics   Node: 9260e3d60b98

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 2

A substitution h : V → FreeMonoid Sigma is nonerasing if the image h(v) of every variable v is not the empty word.
-/

/-- A substitution is nonerasing if every variable maps to a nonempty word. -/
def word_subst_is_nonerasing {V Sigma : Type*} (h : V → FreeMonoid Sigma) : Prop := ∀ v, h v ≠ 1
