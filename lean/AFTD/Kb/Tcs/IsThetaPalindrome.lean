import AFTD.Prelude

/-!
# is_theta_palindrome

Topic: combinatorics   Node: 3be318e37db8

Provenance: formalization of a published result. Source: arXiv:2612.29551 Section 2

A word w is a θ-palindrome with respect to an antimorphic involution θ if θ(w) = w.
-/

/-- A word w is a theta-palindrome if θ(w) = w. -/
def is_theta_palindrome {α : Type*} (θ : List α → List α) (w : List α) : Prop := θ w = w
