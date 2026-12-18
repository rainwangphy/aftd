import AFTD.Prelude
import AFTD.Kb.Tcs.IsPerfectCode

/-!
# is_perfect_code_deleteEdges_of_disjoint

Topic: graphs   Node: 172781e44f36

Provenance: formalization of a published result. Source: arXiv:2611.41121, Lemma 1

Let G be a simple graph and C a perfect code of G. If u and v are vertices neither of which belongs to C, then C remains a perfect code of the graph obtained by deleting the edge between u and v.
-/

/-- Deleting an edge whose endpoints are disjoint from a perfect code preserves the code. -/
theorem is_perfect_code_deleteEdges_of_disjoint {V : Type*} (G : SimpleGraph V) (C : Set V)
    (hC : is_perfect_code G C) (u v : V) (hu : u ∉ C) (hv : v ∉ C) :
    is_perfect_code (G.deleteEdges {s(u, v)}) C := by
  intro x
  rcases hC x with ⟨c, hc, huniq⟩
  refine ⟨c, ?_, ?_⟩
  · refine ⟨hc.1, ?_⟩
    rcases hc.2 with hcx | hadj
    · exact Or.inl hcx
    · refine Or.inr ?_
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨hadj, ?_⟩
      intro he
      have hmem : c ∈ s(u, v) := by
        rw [← he]
        exact Sym2.mem_mk_left c x
      rcases (Sym2.mem_iff.mp hmem) with hcu | hcv
      · exact hu (hcu ▸ hc.1)
      · exact hv (hcv ▸ hc.1)
  · intro d hd
    apply huniq d
    refine ⟨hd.1, ?_⟩
    rcases hd.2 with hdx | hadjx
    · exact Or.inl hdx
    · exact Or.inr (by
        rw [SimpleGraph.deleteEdges_adj] at hadjx
        exact hadjx.1)
