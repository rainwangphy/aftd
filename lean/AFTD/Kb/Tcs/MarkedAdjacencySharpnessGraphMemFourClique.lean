import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraphAdjIff
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraph

/-!
# marked_adjacency_sharpness_graph_mem_four_clique

Topic: graphs   Node: 929d5c187117

Provenance: helper lemma. step 2 of the proof of arXiv:2612.10969, Theorem 4.1: every vertex lies in a K_4, so the marking vector is all ones

Every vertex v of `marked_adjacency_sharpness_graph` (the graph K_86 ∨ (K_{6,2,1} ∪ K_1) on `Fin 96`) belongs to a 4-clique: there is a `Finset (Fin 96)` s with `IsNClique 4 s` and v ∈ s.
-/

theorem marked_adjacency_sharpness_graph_mem_four_clique (v : Fin 96) :
    ∃ s : Finset (Fin 96), marked_adjacency_sharpness_graph.IsNClique 4 s ∧ v ∈ s := by
  classical
  have key : ∀ w : Fin 96, 3 ≤ w.val →
      marked_adjacency_sharpness_graph.IsNClique 4 ({0, 1, 2, w} : Finset (Fin 96)) := by
    intro w hw
    have h0 : (0 : Fin 96).val = 0 := rfl
    have h1 : (1 : Fin 96).val = 1 := rfl
    have h2 : (2 : Fin 96).val = 2 := rfl
    rw [SimpleGraph.isNClique_iff]
    constructor
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rw [marked_adjacency_sharpness_graph_adj_iff]
      refine ⟨hab, ?_⟩
      have hab' : a.val ≠ b.val := fun e => hab (Fin.ext e)
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      all_goals
        intro hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hmem
        omega
  by_cases hv : 3 ≤ v.val
  · exact ⟨_, key v hv, by simp⟩
  · refine ⟨_, key 3 (by decide), ?_⟩
    have h0 : (0 : Fin 96).val = 0 := rfl
    have h1 : (1 : Fin 96).val = 1 := rfl
    have h2 : (2 : Fin 96).val = 2 := rfl
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
