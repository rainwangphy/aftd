import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphDominationNumber
import AFTD.Kb.Tcs.SimpleGraphIsDominating
import AFTD.Kb.Tcs.SimpleGraphIsDominatingUniv

/-!
# simple_graph_domination_number_le_of_le

Topic: graphs   Node: 75efa5349afb

Provenance: helper lemma. arXiv:2611.41121

Let G and H be simple graphs on a finite vertex type V such that H is a subgraph of G (H ≤ G). Then the domination number of G is at most the domination number of H.
-/

/-- Domination number is antitone with respect to subgraph inclusion on finite graphs. -/
theorem simple_graph_domination_number_le_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : H ≤ G) :
    simple_graph_domination_number G ≤ simple_graph_domination_number H := by
  unfold simple_graph_domination_number
  apply csInf_le_csInf
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  · exact ⟨Fintype.card V, Finset.univ, by simpa using simple_graph_is_dominating_univ H, by simp⟩
  · rintro k ⟨S, hS, rfl⟩
    refine ⟨S, ?_, rfl⟩
    intro v
    rcases hS v with hv | ⟨u, hu, huv⟩
    · exact Or.inl hv
    · exact Or.inr ⟨u, hu, h huv⟩
