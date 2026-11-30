import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph
import AFTD.Kb.Tcs.IsRGather
import AFTD.Kb.Tcs.IsRatioConvexCluster

/-!
# is_ratio_convex_gather

Topic: approximation   Node: 6c038901be52

Provenance: formalization of a published result. Source: arXiv:2611.30875 Definition 1

A collection S : Set (Set V) is an alpha-ratio-convex r-gather in an edge-weighted graph G on vertex type V if is_r_gather r S holds and every cluster C in S is alpha-ratio-convex in G (is_ratio_convex_cluster G α C).
-/

/-- An r-gather S is α-ratio-convex in G if every cluster of S is α-ratio-convex in G. -/
def is_ratio_convex_gather {V : Type*} (G : EdgeWeightedGraph V) (r : ℕ) (α : ℝ) (S : Set (Set V)) : Prop := is_r_gather r S ∧ ∀ C ∈ S, is_ratio_convex_cluster G α C
