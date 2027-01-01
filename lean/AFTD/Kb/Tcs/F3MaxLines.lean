import AFTD.Prelude
import AFTD.Kb.Tcs.F3LineCount

/-!
# f3_max_lines

Topic: combinatorics   Node: 3b97be4e6244

Provenance: formalization of a published result. Source: arXiv:2612.49715, Conjecture 1.1, Section 1. The extra convention for an empty family does not occur in the conjecture.

For natural numbers n and m, f3_max_lines n m is the supremum of f3_line_count S over the m-element subsets S of the space of functions from Fin n to ZMod 3, with the empty supremum in the natural numbers taken as zero.
-/

/-- For natural numbers n and m, f3_max_lines n m is the supremum of f3_line_count S over the m-element subsets S of the space of functions from Fin n to ZMod 3, with the empty supremum in the natural numbers taken as zero. -/
def f3_max_lines (n m : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → ZMod 3)).powersetCard m).sup f3_line_count
