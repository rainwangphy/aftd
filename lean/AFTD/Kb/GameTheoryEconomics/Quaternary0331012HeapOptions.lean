import AFTD.Prelude

/-!
# quaternary_0331012_heap_options

Topic: combinatorial_games   Node: b239cf296b59

Provenance: formalization of a published result. Source: arXiv:2611.29198, Theorem 5.4

In the quaternary game 0.331012, the set of heap sizes reachable by a legal move on a single heap of size h (removal to size 0 if h ∈ {1, 2, 3, 5}, and subtraction to h - 1 if 1 < h, h - 2 if 2 < h, and h - 6 if 6 < h).
-/

/-- Single-heap move options in the quaternary game 0.331012. -/
def quaternary_0331012_heap_options (h : ℕ) : Finset ℕ :=
  (if h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 5 then {0} else ∅) ∪
  (if 1 < h then {h - 1} else ∅) ∪
  (if 2 < h then {h - 2} else ∅) ∪
  (if 6 < h then {h - 6} else ∅)
