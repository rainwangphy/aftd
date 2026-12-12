import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFiveCommonNeighborGraph
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.SharpCubicSideTwoImmuneOfFiveCommonNeighborConnected

/-!
# sharp_cubic_side_two_immune_five_common_neighbor_card_three

Topic: graphs   Node: cb914947e3d9

Provenance: helper lemma. scout/2611-26556-edge-cuts-of-bounded-degree-in-sparse-graphs.md

Base case of OP-3524 for |H| = 3: If G is a finite simple bipartite graph on H ⊕ L with |H| = 3, every vertex of L having degree 3, and 2 * |L| = 5 * (|H| - 1) = 10, then G is 2-immune and its five-common-neighbor graph on H is connected.
-/

open scoped Classical in
/-- At |H| = 3, the sharp bipartite graph G is 2-immune and its five-common-neighbor graph is connected. -/
theorem sharp_cubic_side_two_immune_five_common_neighbor_card_three
    {H L : Type*} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (G : SimpleGraph (H ⊕ L)) (hG : G ≤ completeBipartiteGraph H L)
    (hH : Fintype.card H = 3)
    (hL_deg : ∀ l : L, G.degree (Sum.inr l) = 3)
    (hsharp : 2 * Fintype.card L = 5 * (Fintype.card H - 1)) :
    graph_is_d_immune G 2 ∧ (bipartite_five_common_neighbor_graph G).Connected := by
  have hL : Fintype.card L = 5 := by omega
  have hAdj : ∀ (h : H) (l : L), G.Adj (Sum.inl h) (Sum.inr l) := by
    intro h l
    have hsub : G.neighborFinset (Sum.inr l) ⊆ Finset.univ.image (Sum.inl : H → H ⊕ L) := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      have h_bip := hG hx
      cases x with
      | inl h' => simp
      | inr l' => simp [completeBipartiteGraph] at h_bip
    have hcard_img : (Finset.univ.image (Sum.inl : H → H ⊕ L)).card = 3 := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective]
      simp [hH]
    have hcard_deg : (G.neighborFinset (Sum.inr l)).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hL_deg]
    have heq : G.neighborFinset (Sum.inr l) = Finset.univ.image (Sum.inl : H → H ⊕ L) := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hcard_img, hcard_deg]
    have hmem : (Sum.inl h : H ⊕ L) ∈ Finset.univ.image (Sum.inl : H → H ⊕ L) := by
      simp
    rw [← heq, SimpleGraph.mem_neighborFinset] at hmem
    exact hmem.symm
  have hadj_all : ∀ u v : H, u ≠ v → (bipartite_five_common_neighbor_graph G).Adj u v := by
    intro u v hne
    have hsub : Finset.univ.image (Sum.inr : L → H ⊕ L) ⊆
        G.neighborFinset (Sum.inl u) ∩ G.neighborFinset (Sum.inl v) := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨l, rfl⟩ := hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨hAdj u l, hAdj v l⟩
    have hcard_img : (Finset.univ.image (Sum.inr : L → H ⊕ L)).card = 5 := by
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      simp [hL]
    have h5 : 5 ≤ (G.neighborFinset (Sum.inl u) ∩ G.neighborFinset (Sum.inl v)).card := by
      rw [← hcard_img]
      exact Finset.card_le_card hsub
    dsimp [bipartite_five_common_neighbor_graph]
    refine ⟨hne, ?_⟩
    convert h5
  have hconn : (bipartite_five_common_neighbor_graph G).Connected := by
    have hpreconn : (bipartite_five_common_neighbor_graph G).Preconnected := by
      intro u v
      by_cases h : u = v
      · subst h
        exact SimpleGraph.Reachable.refl u
      · exact (hadj_all u v h).reachable
    have hnonempty : Nonempty H := by
      have : 0 < Fintype.card H := by omega
      exact Fintype.card_pos_iff.mp this
    exact ⟨hpreconn⟩
  refine ⟨sharp_cubic_side_two_immune_of_five_common_neighbor_connected G hG (by omega) hL_deg hsharp hconn, hconn⟩
