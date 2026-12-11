import AFTD.Prelude

/-!
# regular_graph_two_mul_induced_edges_add_cut_eq

Topic: graphs   Node: 98f89e1f5433

Provenance: helper lemma. arXiv:2612.14509 Lemma 3

In any d-regular simple graph on a finite vertex set U, for any subset S of U, twice the number of edges induced by S plus the number of cut edges between S and U \ S equals d * |S|.
-/

/-- In any d-regular simple graph on a finite vertex set, twice the number of induced edges of a subset S plus the cut edges between S and its complement equals d times the size of S. -/
theorem regular_graph_two_mul_induced_edges_add_cut_eq
    {U : Type*} [Fintype U] [DecidableEq U] (H : SimpleGraph U) [DecidableRel H.Adj]
    {d : ℕ} (hreg : H.IsRegularOfDegree d) (S : Finset U) :
    2 * (H.induce (S : Set U)).edgeFinset.card + (H.interedges S (Finset.univ \ S)).card = d * S.card := by
  have h1 : 2 * (H.induce (S : Set U)).edgeFinset.card = (H.interedges S S).card := by
    rw [(H.induce (S : Set U)).two_mul_card_edgeFinset]
    refine Finset.card_bij' (fun ⟨x, y⟩ _ ↦ (x.1, y.1))
      (fun ⟨u, v⟩ h ↦ (⟨⟨u, (H.mem_interedges_iff.1 h).1⟩, ⟨v, (H.mem_interedges_iff.1 h).2.1⟩⟩))
      ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      rw [SimpleGraph.mem_interedges_iff]
      exact ⟨Finset.mem_coe.mp x.2, Finset.mem_coe.mp y.2, h⟩
    · rintro ⟨u, v⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (H.mem_interedges_iff.1 h).2.2
    · rintro ⟨x, y⟩ _
      simp
    · rintro ⟨u, v⟩ _
      simp
  have h2 : (H.interedges S S).card + (H.interedges S (Finset.univ \ S)).card = (H.interedges S Finset.univ).card := by
    have hd : Disjoint (H.interedges S S) (H.interedges S (Finset.univ \ S)) :=
      H.interedges_disjoint_right S disjoint_sdiff_self_right
    rw [← Finset.card_union_of_disjoint hd]
    congr 1
    ext ⟨u, v⟩
    simp only [SimpleGraph.mem_interedges_iff, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  have h3 : (H.interedges S Finset.univ).card = ∑ u ∈ S, H.degree u := by
    change (Rel.interedges H.Adj S Finset.univ).card = ∑ u ∈ S, H.degree u
    rw [Rel.interedges_eq_biUnion]
    rw [Finset.card_biUnion]
    · congr 1
      ext u
      simp only [Finset.card_map]
      congr 1
      ext v
      simp [SimpleGraph.neighborFinset]
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 ?_
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.mk.injEq] at h1 h2
      obtain ⟨b1, -, rfl, -⟩ := h1
      obtain ⟨b2, -, h, -⟩ := h2
      exact hxy h.symm
  rw [h1, h2, h3]
  have h (u : U) (hu : u ∈ S) : H.degree u = d := hreg u
  rw [Finset.sum_congr rfl h, Finset.sum_const_nat (fun _ _ => rfl), mul_comm]
