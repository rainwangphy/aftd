import AFTD.Prelude

/-!
# mid_rank

Topic: graphs   Node: 242953906701

Provenance: formalization of a published result. Source: arXiv:2612.25511 Sec. 2.1, Def. 2.1

For a finite type V with decidable equality and a function f : V → ℚ, the mid-rank of an element v ∈ V is the number of elements with smaller value under f plus half of one plus the number of elements with equal value under f.
-/

/-- The mid-rank of an element under a rational-valued function on a finite type. -/
def mid_rank {V : Type*} [Fintype V] [DecidableEq V] (f : V → ℚ) (v : V) : ℚ := ((Finset.univ.filter (fun u => f u < f v)).card : ℚ) +
  ((Finset.univ.filter (fun u => f u = f v)).card + 1 : ℚ) / 2
