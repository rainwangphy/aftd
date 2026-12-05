import AFTD.Prelude
import AFTD.Kb.Tcs.TotallyColoredSubgraphColoring
import AFTD.Kb.Tcs.TotallyColoredIsColorIso

/-!
# totally_colored_subgraph_degree

Topic: graphs   Node: 7d13c28e2bed

Provenance: formalization of a published result. Source: arXiv:2612.05704 (Totally colored (F, φ)-irregular graphs), Sec. 1 (definition of the (F, φ)-degree; subgraphs are not necessarily induced). Set.ncard is 0 for infinite sets; the theorems here use finite G.

The (F, φ)-degree deg_{(G,χ)}(v; F, φ) of a vertex v of a totally coloured simple graph (G, χ) (G : SimpleGraph V, χ : V ⊕ G.edgeSet → C), for a totally coloured simple graph (F, φ) (F : SimpleGraph W, φ : W ⊕ F.edgeSet → C): the number (Set.ncard) of subgraphs H : G.Subgraph (not necessarily induced) with v ∈ H.verts such that totally_colored_is_color_iso F φ H.coe (totally_colored_subgraph_coloring χ H).
-/

/-- The (F, φ)-degree of v in (G, χ): the number of subgraphs of G containing v that, with the inherited colouring, are color-isomorphic to (F, φ). -/
noncomputable def totally_colored_subgraph_degree {V W C : Type*} (G : SimpleGraph V)
    (χ : V ⊕ G.edgeSet → C) (F : SimpleGraph W) (φ : W ⊕ F.edgeSet → C) (v : V) : ℕ :=
  {H : G.Subgraph | v ∈ H.verts ∧
    totally_colored_is_color_iso F φ H.coe (totally_colored_subgraph_coloring χ H)}.ncard
