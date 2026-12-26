import AFTD.Prelude

/-!
# simple_graph_swap_graph

Topic: graphs   Node: 381b8b52efc6

Provenance: helper lemma. step towards op_4532_planar_reconfiguration_stable_upper_bound

The swap graph of a matching M in a simple graph G: the graph obtained from G by adding an edge uv whenever u is matched to some u', v is matched to some v', and u' and v' are adjacent in G.
-/

/-- The swap graph of a matching M in G: G together with edges joining the partners of the ends of every edge of G. -/
abbrev simple_graph_swap_graph {V : Type*} (G : SimpleGraph V) (M : G.Subgraph) (hM : M.IsMatching) :
    SimpleGraph V where
  Adj u v := G.Adj u v ∨ ∃ a b, M.Adj u a ∧ M.Adj v b ∧ G.Adj a b
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨a, b, hua, hvb, hab⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨b, a, hvb, hua, hab.symm⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with h | ⟨a, b, hua, hub, hab⟩
    · exact G.loopless.irrefl u h
    · have hu : u ∈ M.verts := M.edge_vert hua
      obtain ⟨w, -, huniq⟩ := hM hu
      have hab' : a = b := (huniq a hua).trans (huniq b hub).symm
      rw [hab'] at hab
      exact G.loopless.irrefl b hab⟩
