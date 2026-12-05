import AFTD.Prelude

/-!
# totally_colored_subgraph_coloring

Topic: graphs   Node: 7fbcd9a6d5c7

Provenance: formalization of a published result. Source: arXiv:2612.05704 (Totally colored (F, φ)-irregular graphs), Sec. 1: 'any subgraph F′ of G inherits the coloring from χ and is regarded as a totally C-colored subgraph of (G, χ)'.

For a simple graph G on V, a total colouring χ : V ⊕ G.edgeSet → C and a subgraph H : G.Subgraph, the inherited total colouring of H.coe (the subgraph as a simple graph on the subtype H.verts), a function H.verts ⊕ H.coe.edgeSet → C: a vertex w ∈ H.verts gets χ (Sum.inl w), and an edge e of H.coe gets χ (Sum.inr e') where e' is the edge Sym2.map Subtype.val e of G.
-/

/-- The total colouring a subgraph inherits: vertices and edges of H keep their colours under χ. -/
def totally_colored_subgraph_coloring {V C : Type*} {G : SimpleGraph V} (χ : V ⊕ G.edgeSet → C)
    (H : G.Subgraph) : H.verts ⊕ H.coe.edgeSet → C :=
  Sum.elim (fun w => χ (Sum.inl w.1))
    (fun e => χ (Sum.inr ⟨Sym2.map Subtype.val e.1, by
      obtain ⟨e, he⟩ := e
      induction e using Sym2.ind with
      | h a b => exact H.edgeSet_subset ((H.mem_edgeSet).2 he)⟩))
