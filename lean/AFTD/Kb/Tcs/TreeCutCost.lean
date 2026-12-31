import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedTree

/-!
# tree_cut_cost

Topic: algorithms   Node: 8ff48e307116

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:379

Given a finite type V, a capacitated tree T : CapacitatedTree V, and a coloring x : T.VT → Bool, tree_cut_cost T x is the rational value (∑ u : T.VT, ∑ v : T.VT, if x u ≠ x v then T.capacity u v else 0) / 2.
-/

/-- The cut cost in a capacitated tree T under a vertex coloring x. -/
def tree_cut_cost {V : Type*} [Fintype V] (T : CapacitatedTree V)
    (x : T.VT → Bool) : ℚ :=
  haveI := T.fintypeVT
  haveI := T.decEqVT
  (∑ u : T.VT, ∑ v : T.VT, if x u ≠ x v then T.capacity u v else 0) / 2
