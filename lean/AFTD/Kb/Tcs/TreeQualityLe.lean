import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedTree
import AFTD.Kb.Tcs.TreeMinCut
import AFTD.Kb.Tcs.CayleyCutWeight

/-!
# tree_quality_le

Topic: algorithms   Node: a6cef6e24704

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:382

For a finite additive abelian group G with decidable equality, a capacitated tree T on G has quality at most α : ℝ with respect to weights w : G → ℚ if for every subset S : Finset G, (tree_min_cut T S : ℝ) ≤ α * (cayley_cut_weight w S : ℝ).
-/

/-- A capacitated tree has quality at most α if every tree cut is at most α times the graph cut weight. -/
def tree_quality_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : CapacitatedTree G) (w : G → ℚ) (α : ℝ) : Prop :=
  ∀ S : Finset G, (tree_min_cut T S : ℝ) ≤ α * (cayley_cut_weight w S : ℝ)
