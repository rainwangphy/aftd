import AFTD.Prelude

/-!
# graph_geodesic_common_neighbor_at_most_three

Topic: graphs   Node: fa85df9aa2fe

Provenance: helper lemma. Geodesic edge-count reduction toward arXiv:2611.34295.

For an isometric finite vertex sequence in a simple graph, any graph vertex is adjacent to at most three vertices of the sequence.
-/

lemma graph_geodesic_common_neighbor_at_most_three_nat_dist_le_two (T : Finset ℕ)
    (h : ∀ a ∈ T, ∀ b ∈ T, Nat.dist a b ≤ 2) :
    T.card ≤ 3 := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · set m := T.min' hne
    have hm : m ∈ T := Finset.min'_mem T hne
    have hsub : T ⊆ Finset.Icc m (m + 2) := by
      intro a ha
      rw [Finset.mem_Icc]
      have hma : m ≤ a := Finset.min'_le T a ha
      have hdist : Nat.dist a m ≤ 2 := h a ha m hm
      rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hma] at hdist
      exact ⟨hma, by omega⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega

theorem graph_geodesic_common_neighbor_at_most_three {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (v : Fin (d+1) → V) (hgeo : ∀ i j, G.dist (v i) (v j) = Nat.dist i.val j.val) (x : V) :
  ((Finset.univ : Finset (Fin (d+1))).filter (fun i => G.Adj x (v i))).card ≤ 3 := by
  set S := (Finset.univ : Finset (Fin (d+1))).filter (fun i => G.Adj x (v i))
  let emb : Fin (d+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  set T := S.map emb
  have hcard : S.card = T.card := (Finset.card_map emb).symm
  rw [hcard]
  apply graph_geodesic_common_neighbor_at_most_three_nat_dist_le_two
  intro a ha b hb
  rcases Finset.mem_map.mp ha with ⟨i, hi, rfl⟩
  rcases Finset.mem_map.mp hb with ⟨j, hj, rfl⟩
  have hi' : G.Adj x (v i) := (Finset.mem_filter.mp hi).2
  have hj' : G.Adj x (v j) := (Finset.mem_filter.mp hj).2
  change Nat.dist i.val j.val ≤ 2
  rw [← hgeo i j]
  exact G.dist_le (SimpleGraph.Walk.cons hi'.symm (SimpleGraph.Walk.cons hj' SimpleGraph.Walk.nil))
