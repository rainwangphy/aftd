import AFTD.Prelude
import AFTD.Kb.Tcs.EdgeWeightedGraph

/-!
# gather_diam

Topic: approximation   Node: 246ed77b0a5f

Provenance: formalization of a published result. Source: arXiv:2611.30875 Definition 1

For an edge-weighted graph G on vertex type V and a collection of subsets S : Set (Set V), gather_diam G S is the supremum of G.dist u v over all clusters C in S and all vertices u, v in C.
-/

/-- The diameter or cost of a partition S in G is the supremum of distances between pairs of vertices in the same cluster. -/
noncomputable def gather_diam {V : Type*} (G : EdgeWeightedGraph V) (S : Set (Set V)) : ℝ := ⨆ (C ∈ S) (u ∈ C) (v ∈ C), G.dist u v
