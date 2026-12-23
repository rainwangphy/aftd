import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# IsGraphIndepRadius

Topic: graphs   Node: 9f97169fdccf

Provenance: formalization of a published result. Source: Bariffi, Cohen, Wachter-Zeh and Yaakobi, arXiv:2612.27023, Theorem IV.13, and Yu, Ge and Schwartz, arXiv:2612.29650, Theorem 4. The first-zero predicate is expressed for any finite simple graph as in OP-3937.

For any finite type V with decidable equality, a simple graph G on V and a real r, IsGraphIndepRadius G r means that r is positive, the independence polynomial of G vanishes at −r, and its value at −z is strictly positive for every real z with 0 ≤ z < r. Adjacency is decided classically.
-/

/-- The first positive zero of the signed independence polynomial, with positivity to its left. -/
def IsGraphIndepRadius {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : ℝ) : Prop :=
  letI : DecidableRel G.Adj := Classical.decRel _
  let P := graph_indep_poly G
  0 < r ∧ P.eval (-r) = 0 ∧ ∀ z : ℝ, 0 ≤ z → z < r → 0 < P.eval (-z)
