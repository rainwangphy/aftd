import AFTD.Prelude

/-!
# DowPatternOccurrence

Topic: combinatorics   Node: 4419fc8e7cef

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

An occurrence of a repeat pattern (w = u p v p z) or a return pattern (w = u p v p^R z) with p non-empty in a word w is given by a factorization (u, p, v, q, z) where q = p or q = p.reverse.
-/

/-- An occurrence of a repeat or return pattern in a word w. -/
structure DowPatternOccurrence {α : Type*} (w : List α) where
  u : List α
  p : List α
  v : List α
  q : List α
  z : List α
  hp : p ≠ []
  hq : q = p ∨ q = p.reverse
  hw : w = u ++ p ++ v ++ q ++ z
