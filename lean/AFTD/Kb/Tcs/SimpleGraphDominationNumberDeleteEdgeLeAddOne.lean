import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphDominationNumber
import AFTD.Kb.Tcs.SimpleGraphIsDominating
import AFTD.Kb.Tcs.SimpleGraphExistsDominatingInsertOfDeleteEdge
import AFTD.Kb.Tcs.SimpleGraphIsDominatingUniv

/-!
# simple_graph_domination_number_delete_edge_le_add_one

Topic: graphs   Node: e1162b4f1469

Provenance: helper lemma. arXiv:2611.41121

For every finite simple graph G and every edge e of G, deleting e increases the domination number by at most 1: γ(G - e) ≤ γ(G) + 1.
-/

/-- Single-edge deletion increases the domination number by at most 1. -/
theorem simple_graph_domination_number_delete_edge_le_add_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) (e : Sym2 V) (he : e ∈ G.edgeSet) :
    simple_graph_domination_number (G.deleteEdges {e}) ≤ simple_graph_domination_number G + 1 := by
  classical
  -- A minimum dominating set of G exists, witnessed via the infimum.
  have hne : {k : ℕ | ∃ S : Finset V, simple_graph_is_dominating G (S : Set V) ∧ S.card = k}.Nonempty :=
    ⟨Fintype.card V, Finset.univ, by simpa using simple_graph_is_dominating_univ G, by simp⟩
  obtain ⟨S, hSdom, hScard⟩ := Nat.sInf_mem hne
  -- Adding one vertex to S dominates G - e.
  obtain ⟨v, hvdom⟩ := simple_graph_exists_dominating_insert_of_delete_edge G e he (S : Set V) hSdom
  have hbound : simple_graph_domination_number (G.deleteEdges {e}) ≤ (insert v S).card := by
    unfold simple_graph_domination_number
    exact Nat.sInf_le ⟨insert v S, by simpa using hvdom, rfl⟩
  have hcard : (insert v S).card ≤ S.card + 1 := Finset.card_insert_le v S
  calc simple_graph_domination_number (G.deleteEdges {e}) ≤ (insert v S).card := hbound
    _ ≤ S.card + 1 := hcard
    _ = simple_graph_domination_number G + 1 := by
        rw [hScard]
        rfl
