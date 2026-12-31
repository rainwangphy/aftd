import AFTD.Prelude
import AFTD.Kb.Tcs.CayleyCutWeight
import AFTD.Kb.Tcs.CapacitatedTree
import AFTD.Kb.Tcs.TreeMinCut

/-!
# tree_dominates

Topic: algorithms   Node: 4f4700830fa2

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:389

For a finite additive abelian group G with decidable equality, a capacitated tree T on G dominates weights w : G → ℚ if for every subset S : Finset G, cayley_cut_weight w S ≤ tree_min_cut T S.
-/

/-- A capacitated tree dominates the Cayley cut weights if every cut cost in the tree is at least the graph cut weight. -/
def tree_dominates {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : CapacitatedTree G) (w : G → ℚ) : Prop :=
  ∀ S : Finset G, cayley_cut_weight w S ≤ tree_min_cut T S
