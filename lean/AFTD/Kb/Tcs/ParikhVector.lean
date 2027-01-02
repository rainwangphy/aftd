import AFTD.Prelude

/-!
# parikh_vector

Topic: combinatorics   Node: 706c1a4bc9c3

Provenance: formalization of a published result. Source: arXiv:2612.43809 Section 2

The Parikh vector of a binary word w over {0, 1} is the pair (w.count 0, w.count 1) counting the occurrences of 0 and 1 in w.
-/

/-- The Parikh vector of a binary word, counting occurrences of 0 and 1. -/
def parikh_vector (w : List (Fin 2)) : ℕ × ℕ := (w.count 0, w.count 1)
