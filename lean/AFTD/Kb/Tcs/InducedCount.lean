import AFTD.Prelude

/-!
# induced_count

Topic: approximation   Node: 2c9e4ca3abb8

Provenance: formalization of a published result. Source: scout/2612-46250-a-uniform-3-approximation-for-locally-greedy-superstrings.md:258

The number of occurrences of pattern s in word w induced by placement family P, defined as the number of distinct start positions j of s in w such that the occurrence interval [j, j + |s|] is contained in the interval [i, i + |u|] of some placement (u, i) in P.
-/

/-- The number of occurrences of s in w whose interval is contained in at least one placement in P. -/
def induced_count {α : Type*} [DecidableEq α] (w s : List α) (P : Finset (List α × ℕ)) : ℕ :=
  ((Finset.range (w.length + 1)).filter fun j =>
    s <+: w.drop j ∧ ∃ p ∈ P, p.2 ≤ j ∧ j + s.length ≤ p.2 + p.1.length).card
