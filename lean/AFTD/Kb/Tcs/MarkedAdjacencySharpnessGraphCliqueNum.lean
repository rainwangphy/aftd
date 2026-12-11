import AFTD.Prelude
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraphAdjIff
import AFTD.Kb.Tcs.MarkedAdjacencySharpnessGraph

/-!
# marked_adjacency_sharpness_graph_clique_num

Topic: graphs   Node: c8481137a450

Provenance: helper lemma. step 1 of the proof of arXiv:2612.10969, Theorem 4.1: ω(G*) = 86 + 3 = 89

The clique number (`SimpleGraph.cliqueNum`) of `marked_adjacency_sharpness_graph` (the graph K_86 ∨ (K_{6,2,1} ∪ K_1) on `Fin 96`) is 89.
-/

theorem in1832_clique_card_le (s : Finset (Fin 96))
    (hs : marked_adjacency_sharpness_graph.IsClique s) : s.card ≤ 89 := by
  have h1 : s.card ≤ (Finset.range 89).card := by
    apply Finset.card_le_card_of_injOn (fun v : Fin 96 =>
      if v.val < 86 then v.val else if v.val < 92 then 86 else if v.val < 94 then 87 else 88)
    · intro v _
      simp only [Finset.coe_range, Set.mem_Iio]
      split_ifs <;> omega
    · intro a ha b hb hab
      simp only at hab
      by_contra hne
      have hadj := hs ha hb hne
      rw [marked_adjacency_sharpness_graph_adj_iff] at hadj
      have hne' : a.val ≠ b.val := fun e => hne (Fin.ext e)
      have ha96 := a.isLt
      have hb96 := b.isLt
      split_ifs at hab <;> omega
  simpa using h1

theorem marked_adjacency_sharpness_graph_clique_num :
    marked_adjacency_sharpness_graph.cliqueNum = 89 := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := marked_adjacency_sharpness_graph.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    exact in1832_clique_card_le s hs.isClique
  · have hc : marked_adjacency_sharpness_graph.IsClique
        ((Finset.univ.filter (fun v : Fin 96 => v.val < 87 ∨ v.val = 92 ∨ v.val = 94) :
          Finset (Fin 96)) : Set (Fin 96)) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha hb
      rw [marked_adjacency_sharpness_graph_adj_iff]
      refine ⟨hab, ?_⟩
      have hne' : a.val ≠ b.val := fun e => hab (Fin.ext e)
      omega
    have hcard : (Finset.univ.filter
        (fun v : Fin 96 => v.val < 87 ∨ v.val = 92 ∨ v.val = 94)).card = 89 := by
      decide +kernel
    have := hc.card_le_cliqueNum
    omega
