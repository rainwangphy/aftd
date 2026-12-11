import AFTD.Prelude

/-!
# word_subst_is_periodic

Topic: combinatorics   Node: 9dd2096fbc3e

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 2

A substitution h : V → FreeMonoid Sigma is periodic if there exists a nonempty word r in FreeMonoid Sigma such that every variable image h(v) is a power of r.
-/

/-- A substitution is periodic if all variable images are powers of a common nonempty word. -/
def word_subst_is_periodic {V Sigma : Type*} (h : V → FreeMonoid Sigma) : Prop := ∃ (r : FreeMonoid Sigma), r ≠ 1 ∧ ∀ v, ∃ k : ℕ, h v = r ^ k
