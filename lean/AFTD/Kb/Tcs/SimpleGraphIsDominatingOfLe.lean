import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDominating

/-!
# simple_graph_is_dominating_of_le

Topic: graphs   Node: 98e8c9f49dc2

Provenance: helper lemma. arXiv:2611.41121

Let G and H be simple graphs on a vertex type V such that H is a subgraph of G (H ≤ G). If S is a dominating set of H, then S is a dominating set of G.
-/

/-- A dominating set of a subgraph is a dominating set of the supergraph. -/
theorem simple_graph_is_dominating_of_le {V : Type*} {G H : SimpleGraph V} (h : H ≤ G)
    {S : Set V} (hS : simple_graph_is_dominating H S) :
    simple_graph_is_dominating G S := by
  intro v
  rcases hS v with hv | ⟨u, hu, huv⟩
  · exact Or.inl hv
  · exact Or.inr ⟨u, hu, h huv⟩
