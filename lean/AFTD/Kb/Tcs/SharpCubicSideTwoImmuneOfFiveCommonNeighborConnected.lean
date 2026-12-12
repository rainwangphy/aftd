import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFiveCommonNeighborGraph
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# sharp_cubic_side_two_immune_of_five_common_neighbor_connected

Topic: graphs   Node: 42e9a56e3c1e

Provenance: formalization of a published result. Source: scout/2611-26556-edge-cuts-of-bounded-degree-in-sparse-graphs.md

Sufficiency in OP-3524: Let G be a finite simple bipartite graph on H ⊕ L with parts H and L such that |H| ≥ 3, every vertex of L has degree 3, and 2 * |L| = 5 * (|H| - 1). If the five-common-neighbor graph of G on H is connected, then G is 2-immune.
-/

lemma sharp_cubic_side_two_immune_of_five_common_neighbor_connected_walk_mem_of_no_edges
    {V : Type*} (G : SimpleGraph V) (S : Set V)
    (h_no_edge : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    {u v : V} (hu : u ∈ S) (w : G.Walk u v) : v ∈ S := by
  induction w with
  | nil => exact hu
  | @cons x y z hadj w' ih =>
    have hy : y ∈ S := by
      by_contra hny
      exact h_no_edge x hu y hny hadj
    exact ih hy

open scoped Classical in
lemma sharp_cubic_side_two_immune_of_five_common_neighbor_connected_codeg_le_four
    {H L : Type*} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (G : SimpleGraph (H ⊕ L)) (A : Finset (H ⊕ L))
    (hA_deg : ∀ u ∈ A, (G.neighborFinset u \ A).card ≤ 2)
    (hAc_deg : ∀ v ∈ Aᶜ, (G.neighborFinset v ∩ A).card ≤ 2)
    (u v : H) (hu : Sum.inl u ∈ A) (hv : Sum.inl v ∉ A) :
    (G.neighborFinset (Sum.inl u) ∩ G.neighborFinset (Sum.inl v)).card ≤ 4 := by
  let X := G.neighborFinset (Sum.inl u) ∩ G.neighborFinset (Sum.inl v)
  have h_split : X.card = (X.filter (fun x => x ∈ A)).card + (X.filter (fun x => x ∉ A)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext x
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_filter]
      intro x _ h1 h2
      exact h2 h1
  have h1 : X.filter (fun x => x ∈ A) ⊆ G.neighborFinset (Sum.inl v) ∩ A := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_inter] at hx ⊢
    exact ⟨hx.1.2, hx.2⟩
  have h2 : X.filter (fun x => x ∉ A) ⊆ G.neighborFinset (Sum.inl u) \ A := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [Finset.mem_inter] at hx
    rw [Finset.mem_sdiff]
    exact ⟨hx.1.1, hx.2⟩
  have c1 := (Finset.card_le_card h1).trans (hAc_deg (Sum.inl v) (by simpa using hv))
  have c2 := (Finset.card_le_card h2).trans (hA_deg (Sum.inl u) hu)
  change X.card ≤ 4
  omega

open scoped Classical in
lemma sharp_cubic_side_two_immune_of_five_common_neighbor_connected_exists_mem_and_not_mem
    {H L : Type*} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (G : SimpleGraph (H ⊕ L)) (hG : G ≤ completeBipartiteGraph H L)
    (hL_deg : ∀ l : L, G.degree (Sum.inr l) = 3)
    (A : Finset (H ⊕ L))
    (hA_ne : A.Nonempty)
    (hAc_ne : (Aᶜ : Finset (H ⊕ L)).Nonempty)
    (hA_deg : ∀ u ∈ A, (G.neighborFinset u \ A).card ≤ 2)
    (hAc_deg : ∀ v ∈ Aᶜ, (G.neighborFinset v ∩ A).card ≤ 2) :
    (∃ u : H, Sum.inl u ∈ A) ∧ (∃ v : H, Sum.inl v ∉ A) := by
  constructor
  · by_contra! h_all_not
    obtain ⟨x, hx⟩ := hA_ne
    have hx_inr : ∃ l : L, x = Sum.inr l := by
      cases x with
      | inl u => exact (h_all_not u hx).elim
      | inr l => exact ⟨l, rfl⟩
    obtain ⟨l, rfl⟩ := hx_inr
    have h_sub : G.neighborFinset (Sum.inr l) ⊆ G.neighborFinset (Sum.inr l) \ A := by
      intro y hy
      rw [Finset.mem_sdiff]
      refine ⟨hy, ?_⟩
      rw [G.mem_neighborFinset] at hy
      have hcb := hG hy
      cases y with
      | inl u => exact h_all_not u
      | inr l' =>
        revert hcb
        simp [completeBipartiteGraph]
    have h_card := (Finset.card_le_card h_sub).trans (hA_deg (Sum.inr l) hx)
    rw [G.card_neighborFinset_eq_degree, hL_deg l] at h_card
    omega
  · by_contra! h_all_in
    obtain ⟨x, hx⟩ := hAc_ne
    have hx_inr : ∃ l : L, x = Sum.inr l := by
      cases x with
      | inl u =>
        have : Sum.inl u ∈ A := h_all_in u
        have : Sum.inl u ∉ A := by simpa using hx
        contradiction
      | inr l => exact ⟨l, rfl⟩
    obtain ⟨l, rfl⟩ := hx_inr
    have h_sub : G.neighborFinset (Sum.inr l) ⊆ G.neighborFinset (Sum.inr l) ∩ A := by
      intro y hy
      rw [Finset.mem_inter]
      refine ⟨hy, ?_⟩
      rw [G.mem_neighborFinset] at hy
      have hcb := hG hy
      cases y with
      | inl u => exact h_all_in u
      | inr l' =>
        revert hcb
        simp [completeBipartiteGraph]
    have h_card := (Finset.card_le_card h_sub).trans (hAc_deg (Sum.inr l) hx)
    rw [G.card_neighborFinset_eq_degree, hL_deg l] at h_card
    omega

open scoped Classical in
/-- Connectedness of the five-common-neighbor graph on H implies 2-immunity of G at sharp density. -/
theorem sharp_cubic_side_two_immune_of_five_common_neighbor_connected
    {H L : Type*} [Fintype H] [Fintype L] [DecidableEq H] [DecidableEq L]
    (G : SimpleGraph (H ⊕ L)) (hG : G ≤ completeBipartiteGraph H L)
    (hH : 3 ≤ Fintype.card H)
    (hL_deg : ∀ l : L, G.degree (Sum.inr l) = 3)
    (hsharp : 2 * Fintype.card L = 5 * (Fintype.card H - 1))
    (hconn : (bipartite_five_common_neighbor_graph G).Connected) :
    graph_is_d_immune G 2 := by
  intro ⟨A, hA⟩
  rcases hA with ⟨hA_ne, hAc_ne, hA_deg, hAc_deg⟩
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ :=
    sharp_cubic_side_two_immune_of_five_common_neighbor_connected_exists_mem_and_not_mem
      G hG hL_deg A hA_ne hAc_ne hA_deg hAc_deg
  let S : Set H := {x : H | Sum.inl x ∈ A}
  have huS : u ∈ S := hu
  have hvS : v ∉ S := hv
  have h_no_edge : ∀ x ∈ S, ∀ y ∉ S, ¬ (bipartite_five_common_neighbor_graph G).Adj x y := by
    intro x hx y hy hadj
    have hcodeg :=
      sharp_cubic_side_two_immune_of_five_common_neighbor_connected_codeg_le_four
        G A hA_deg hAc_deg x y hx hy
    have h5 : 5 ≤ (G.neighborFinset (Sum.inl x) ∩ G.neighborFinset (Sum.inl y)).card := by
      have : (instDecidableEqSum : DecidableEq (H ⊕ L)) = Classical.decEq _ := Subsingleton.elim _ _
      convert hadj.2
    omega
  obtain ⟨w⟩ := hconn.preconnected u v
  exact hvS (sharp_cubic_side_two_immune_of_five_common_neighbor_connected_walk_mem_of_no_edges
    (bipartite_five_common_neighbor_graph G) S h_no_edge huS w)
