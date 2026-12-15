import AFTD.Prelude
import AFTD.Kb.Physics.TreeGraphStateXAmplitude
import AFTD.Kb.Physics.TreeGraphStateExtremalGraph
import AFTD.Kb.Physics.TreeGraphStateExtremalTilts

/-!
# tree_graph_state_extremal_root_two

Topic: quantum_mechanics   Node: 4d7be38c8de4

Provenance: formalization of a published result. Source: arXiv:2612.15830, Lemma 6

For n = 2, the extremal amplitude F_{D_2}(b_2(t)) vanishes at t = √2 - 1.
-/

/-- For n = 2, the extremal amplitude vanishes at t = √2 - 1. -/
theorem tree_graph_state_extremal_root_two :
    tree_graph_state_x_amplitude (tree_graph_state_extremal_graph 2)
      (tree_graph_state_extremal_tilts 2 (Real.sqrt 2 - 1)) = 0 := by
  classical
  simp only [tree_graph_state_x_amplitude, tree_graph_state_extremal_tilts]
  norm_num
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
      ({∅, {0}, {1}, {0, 1}} : Finset (Finset (Fin 2))) := by decide
  rw [huniv]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_pair (by decide)]
  have hcard_empty :
      (SimpleGraph.induce (↑(∅ : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)).edgeFinset.card = 0 := by
    let T := (↑(∅ : Finset (Fin 2)) : Set (Fin 2))
    let G : SimpleGraph T := SimpleGraph.induce (↑(∅ : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)
    have hbot : G = ⊥ := by
      ext x y
      simp only [G, SimpleGraph.induce_adj, SimpleGraph.bot_adj]
      constructor
      · intro _
        have hxmem : (x : Fin 2) ∈ (∅ : Finset (Fin 2)) := x.2
        exact (Finset.notMem_empty (x : Fin 2)) hxmem
      · intro h; exact h.elim
    change G.edgeFinset.card = 0
    calc
      G.edgeFinset.card = Nat.card G.edgeSet := by
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
      _ = Nat.card (⊥ : SimpleGraph T).edgeSet := by
        rw [congrArg SimpleGraph.edgeSet hbot]
      _ = (⊥ : SimpleGraph T).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      _ = 0 := by simp
  have hcard_0 :
      (SimpleGraph.induce (↑({0} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)).edgeFinset.card = 0 := by
    let T := (↑({0} : Finset (Fin 2)) : Set (Fin 2))
    let G : SimpleGraph T := SimpleGraph.induce (↑({0} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)
    have hbot : G = ⊥ := by
      ext x y
      simp only [G, SimpleGraph.induce_adj, SimpleGraph.bot_adj]
      constructor
      · intro h
        have hx : (x : Fin 2) = 0 := Finset.mem_singleton.mp x.2
        have hy : (y : Fin 2) = 0 := Finset.mem_singleton.mp y.2
        have h00 : (tree_graph_state_extremal_graph 2).Adj (0 : Fin 2) 0 := by
          simpa [hx, hy] using h
        exact (tree_graph_state_extremal_graph 2).irrefl (v := (0 : Fin 2)) h00
      · intro h; exact h.elim
    change G.edgeFinset.card = 0
    calc
      G.edgeFinset.card = Nat.card G.edgeSet := by
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
      _ = Nat.card (⊥ : SimpleGraph T).edgeSet := by
        rw [congrArg SimpleGraph.edgeSet hbot]
      _ = (⊥ : SimpleGraph T).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      _ = 0 := by simp
  have hcard_1 :
      (SimpleGraph.induce (↑({1} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)).edgeFinset.card = 0 := by
    let T := (↑({1} : Finset (Fin 2)) : Set (Fin 2))
    let G : SimpleGraph T := SimpleGraph.induce (↑({1} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)
    have hbot : G = ⊥ := by
      ext x y
      simp only [G, SimpleGraph.induce_adj, SimpleGraph.bot_adj]
      constructor
      · intro h
        have hx : (x : Fin 2) = 1 := Finset.mem_singleton.mp x.2
        have hy : (y : Fin 2) = 1 := Finset.mem_singleton.mp y.2
        have h11 : (tree_graph_state_extremal_graph 2).Adj (1 : Fin 2) 1 := by
          simpa [hx, hy] using h
        exact (tree_graph_state_extremal_graph 2).irrefl (v := (1 : Fin 2)) h11
      · intro h; exact h.elim
    change G.edgeFinset.card = 0
    calc
      G.edgeFinset.card = Nat.card G.edgeSet := by
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
      _ = Nat.card (⊥ : SimpleGraph T).edgeSet := by
        rw [congrArg SimpleGraph.edgeSet hbot]
      _ = (⊥ : SimpleGraph T).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      _ = 0 := by simp
  have hcard_pair :
      (SimpleGraph.induce (↑({0,1} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)).edgeFinset.card = 1 := by
    let T := (↑({0,1} : Finset (Fin 2)) : Set (Fin 2))
    let G : SimpleGraph T := SimpleGraph.induce (↑({0,1} : Finset (Fin 2))) (tree_graph_state_extremal_graph 2)
    have hTop : G = ⊤ := by
      ext x y
      simp [G, SimpleGraph.induce, tree_graph_state_extremal_graph]
      fin_cases x <;> fin_cases y <;> simp_all
    change G.edgeFinset.card = 1
    calc
      G.edgeFinset.card = Nat.card G.edgeSet := by
        rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
      _ = Nat.card (⊤ : SimpleGraph T).edgeSet := by
        rw [congrArg SimpleGraph.edgeSet hTop]
      _ = (⊤ : SimpleGraph T).edgeFinset.card := by
        rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
      _ = (Fintype.card T).choose 2 := SimpleGraph.card_edgeFinset_top_eq_card_choose_two
      _ = 1 := by
        have hcard : Fintype.card T = 2 := by
          simp [T]
        rw [hcard]
        norm_num
  rw [hcard_empty, hcard_0, hcard_1, hcard_pair]
  simp
  simp_rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp
  ring_nf
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  rw [hsq]
  norm_num
