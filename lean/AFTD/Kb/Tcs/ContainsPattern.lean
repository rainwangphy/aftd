import AFTD.Prelude
import AFTD.Kb.Tcs.SameRelativeOrder

/-!
# contains_pattern

Topic: combinatorics   Node: 20efe0a2b4fc

Provenance: formalization of a published result. Source: arXiv:2612.40442:77

A list w contains a pattern p if some subsequence of w of length equal to that of p has the same relative order as p.
-/

/-- Predicate checking whether a word w contains a permutation pattern p as a subsequence. -/
def contains_pattern (p : List ℕ) (w : List ℕ) : Bool :=
  (w.sublistsLen p.length).any fun s => same_relative_order s p
