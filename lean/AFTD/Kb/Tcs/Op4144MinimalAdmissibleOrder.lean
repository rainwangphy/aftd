import AFTD.Prelude
import AFTD.Kb.Tcs.KonigMatchingVertexCoverNum
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.GraphMatchingNum

/-!
# op_4144_minimal_admissible_order

Topic: graphs   Node: 6ea18758c302

Provenance: formalization of a published result. Source: arXiv:2612.24884

For matching deficiency d = 1, any connected simple bipartite graph with equal parts of size n, minimum degree at least 2, matching number n - 1, cycle rank 5, and no adjacent degree-two vertices has order at least n ≥ 5.
-/

open Classical in
/-- Minimal admissible order n ≥ 5 for d = 1 critical bipartite graphs with cycle rank 5. -/
theorem op_4144_minimal_admissible_order
    (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)) :
    G.Connected →
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) →
    (∀ v, 2 ≤ G.degree v) →
    (∀ u v, G.Adj u v → ¬ (G.degree u = 2 ∧ G.degree v = 2)) →
    graph_matching_num G = ((n - 1 : ℕ) : ℕ∞) →
    (G.edgeSet.ncard : ℤ) - 2 * (n : ℤ) + 1 = 5 →
    5 ≤ n := by
  intro hconn hbip hdeg _ hmatch _
  have hn_pos : 0 < n := by
    have : Nonempty (Fin n ⊕ Fin n) := hconn.nonempty
    cases this with
    | intro x =>
      cases x with
      | inl a => exact Fin.pos a
      | inr b => exact Fin.pos b
  have hbip_prop : G.IsBipartite := hbip.isBipartite
  have hkonig := konig_matching_vertex_cover_num G hbip_prop
  rw [hmatch] at hkonig
  obtain ⟨c, hc_card_enat, hc_cover⟩ := G.vertexCoverNum_exists
  rw [← hkonig] at hc_card_enat
  have hc_card : c.ncard = n - 1 := by
    have hfin : c.Finite := Set.finite_of_encard_eq_coe hc_card_enat
    have := hfin.cast_ncard_eq
    exact_mod_cast this.trans hc_card_enat
  have hu_exists : ∃ u ∈ Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n), u ∉ c := by
    by_contra! h
    have hsub : Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n) ⊆ c := h
    have hcard : (Set.range (Sum.inl : Fin n → Fin n ⊕ Fin n)).ncard ≤ c.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite c)
    rw [Set.ncard_range_of_injective Sum.inl_injective] at hcard
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  obtain ⟨u, huA, hu_not_c⟩ := hu_exists
  have hv_exists : ∃ v ∈ Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n), v ∉ c := by
    by_contra! h
    have hsub : Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n) ⊆ c := h
    have hcard : (Set.range (Sum.inr : Fin n → Fin n ⊕ Fin n)).ncard ≤ c.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite c)
    rw [Set.ncard_range_of_injective Sum.inr_injective] at hcard
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    omega
  obtain ⟨v, hvB, hv_not_c⟩ := hv_exists
  have hu_nbrs : G.neighborSet u ⊆ c ∩ Set.range Sum.inr := by
    intro w hw
    have hadj : G.Adj u w := hw
    have hw_c : w ∈ c := by
      rcases hc_cover hadj with h1 | h2
      · contradiction
      · exact h2
    have hw_B : w ∈ Set.range Sum.inr := by
      rcases hbip.mem_of_adj hadj with ⟨hu, hw⟩ | ⟨hu, hw⟩
      · exact hw
      · exfalso
        have hdisj := hbip.disjoint
        exact Set.disjoint_iff.mp hdisj ⟨huA, hu⟩
    exact ⟨hw_c, hw_B⟩
  have hv_nbrs : G.neighborSet v ⊆ c ∩ Set.range Sum.inl := by
    intro w hw
    have hadj : G.Adj v w := hw
    have hw_c : w ∈ c := by
      rcases hc_cover hadj with h1 | h2
      · contradiction
      · exact h2
    have hw_A : w ∈ Set.range Sum.inl := by
      rcases hbip.mem_of_adj hadj with ⟨hv, hw⟩ | ⟨hv, hw⟩
      · exfalso
        have hdisj := hbip.disjoint
        exact Set.disjoint_iff.mp hdisj ⟨hv, hvB⟩
      · exact hw
    exact ⟨hw_c, hw_A⟩
  have h_deg_u : 2 ≤ (c ∩ Set.range Sum.inr).ncard := by
    have hcard : (G.neighborSet u).ncard ≤ (c ∩ Set.range Sum.inr).ncard :=
      Set.ncard_le_ncard hu_nbrs (Set.toFinite _)
    have heq : (G.neighborSet u).ncard = G.degree u := by
      have : (G.neighborSet u).Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card, SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext x
      simp
    have := hdeg u
    omega
  have h_deg_v : 2 ≤ (c ∩ Set.range Sum.inl).ncard := by
    have hcard : (G.neighborSet v).ncard ≤ (c ∩ Set.range Sum.inl).ncard :=
      Set.ncard_le_ncard hv_nbrs (Set.toFinite _)
    have heq : (G.neighborSet v).ncard = G.degree v := by
      have : (G.neighborSet v).Finite := Set.toFinite _
      rw [Set.ncard_eq_toFinset_card, SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext x
      simp
    have := hdeg v
    omega
  have h4 : 4 ≤ c.ncard := by
    have hdisj : Disjoint (c ∩ Set.range Sum.inl) (c ∩ Set.range Sum.inr) := by
      rw [Set.disjoint_iff]
      intro x ⟨⟨_, hx1⟩, ⟨_, hx2⟩⟩
      rcases hx1 with ⟨a, rfl⟩
      rcases hx2 with ⟨b, hb⟩
      cases hb
    have hsub : (c ∩ Set.range Sum.inl) ∪ (c ∩ Set.range Sum.inr) ⊆ c := by
      intro x hx
      rcases hx with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx
    have h_add : (c ∩ Set.range Sum.inl).ncard + (c ∩ Set.range Sum.inr).ncard =
        ((c ∩ Set.range Sum.inl) ∪ (c ∩ Set.range Sum.inr)).ncard := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    have h_le : ((c ∩ Set.range Sum.inl) ∪ (c ∩ Set.range Sum.inr)).ncard ≤ c.ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite c)
    omega
  omega
