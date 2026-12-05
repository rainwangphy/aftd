import AFTD.Prelude
import AFTD.Kb.Tcs.TotallyColoredSubgraphDegree

/-!
# totally_colored_is_irregular

Topic: graphs   Node: 1a76b42b9a60

Provenance: formalization of a published result. Source: arXiv:2612.05704 (Totally colored (F, φ)-irregular graphs), Sec. 1 (definition of (F, φ)-irregular).

A totally coloured simple graph (G, χ) with G : SimpleGraph V and χ : V ⊕ G.edgeSet → C is (F, φ)-irregular, for F : SimpleGraph W and φ : W ⊕ F.edgeSet → C, if for all vertices u v : V with u ≠ v, totally_colored_subgraph_degree G χ F φ u ≠ totally_colored_subgraph_degree G χ F φ v.
-/

/-- (G, χ) is (F, φ)-irregular: distinct vertices have distinct (F, φ)-degrees. -/
def totally_colored_is_irregular {V W C : Type*} (G : SimpleGraph V) (χ : V ⊕ G.edgeSet → C)
    (F : SimpleGraph W) (φ : W ⊕ F.edgeSet → C) : Prop :=
  ∀ u v : V, u ≠ v →
    totally_colored_subgraph_degree G χ F φ u ≠ totally_colored_subgraph_degree G χ F φ v
