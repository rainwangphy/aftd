import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph

/-!
# is_ratio_convex_cluster

Topic: approximation   Node: c4e0d05b8262

Provenance: formalization of a published result. Source: arXiv:2611.30875 Definition 1

A cluster C : Set V is alpha-ratio-convex in an edge-weighted graph G on vertex type V if for all u, v in C, the induced distance G.inducedDist C u v is at most alpha * G.dist u v.
-/

/-- A cluster C is α-ratio-convex in G if for all u, v ∈ C, the induced distance in G[C] is at most α times the distance in G. -/
def is_ratio_convex_cluster {V : Type*} (G : EdgeWeightedGraph V) (α : ℝ) (C : Set V) : Prop := ∀ u ∈ C, ∀ v ∈ C, G.inducedDist C u v ≤ α * G.dist u v
