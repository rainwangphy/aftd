import AFTD.Prelude

/-!
# theta_palindromic_conjugates

Topic: combinatorics   Node: e4aad703ea0c

Provenance: formalization of a published result. Source: arXiv:2612.29551 Section 4

The set of θ-palindromic θ-conjugates of a word w is the set of words c such that c is a θ-conjugate of w and c is a θ-palindrome.
-/

/-- The set of theta-conjugates of a word w that are themselves theta-palindromes. -/
def theta_palindromic_conjugates {α : Type*} (θ : List α → List α) (w : List α) : Set (List α) := { c | (∃ u v, w = u ++ v ∧ c = θ v ++ u) ∧ θ c = c }
