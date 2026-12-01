import AFTD.Prelude

/-!
# word_factors

Topic: combinatorics   Node: 8e7fd41ac1f7

Provenance: formalization of a published result. Source: arXiv:2611.35538, Section 1

Given a type A, an infinite word w : ℕ → A, and a natural number n : ℕ, word_factors w n is defined as the set of all lists in List A that can be formed as the factor of length n of w starting at some index i : ℕ, explicitly defined as Set.range (fun i : ℕ => (List.range n).map (fun j => w (i + j))).
-/

/-- The set of length-n factors (as lists in List A) of an infinite word w. -/
def word_factors {A : Type*} (w : ℕ → A) (n : ℕ) : Set (List A) := Set.range (fun i : ℕ => (List.range n).map (fun j => w (i + j)))
