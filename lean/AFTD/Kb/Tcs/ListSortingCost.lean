import AFTD.Prelude

/-!
# list_sorting_cost

Topic: online_algorithms   Node: 38620ceca055

Provenance: original. Related work: arXiv:2610.15438, Section 1.1

The sorting cost of a sequence of reals is the sum of |a - b| over all adjacent pairs (a, b) in the list.
-/

/-- The sum of absolute differences between consecutive elements of a list of reals. -/
noncomputable def list_sorting_cost (l : List ℝ) : ℝ := (List.zipWith (fun a b => |a - b|) l l.tail).sum
