import AFTD.Prelude
import AFTD.Kb.Tcs.IndepNumOutsideClosedNeighborhoodLe
import AFTD.Kb.Tcs.ClosedNeighborSet

/-!
# minimal_exceeding_indep_ratio_expansion_of_graph

Topic: combinatorics   Node: ccc392a553f8

Provenance: helper lemma. arXiv:2612.30807 Lemma 2.2

Let c > 0 and let H be a finite simple graph such that |V(H)| > c alpha(H). If every proper induced subgraph of H satisfies |V(H')| <= c alpha(H'), then for every nonempty independent set I of H, the closed neighborhood satisfies |N_H[I]| > c |I|.
-/

/-- Every nonempty independent set in a minimal graph exceeding the independence ratio expands by factor c. -/
theorem minimal_exceeding_indep_ratio_expansion_of_graph
    {V : Type*} [Fintype V] (H : SimpleGraph V) (c : ℝ) (hc : 0 < c)
    (hH : c * (H.indepNum : ℝ) < Fintype.card V)
    (hmin : ∀ s : Set V, s ≠ Set.univ → (Nat.card s : ℝ) ≤ c * ((H.induce s).indepNum : ℝ))
    (I : Set V) (hI : H.IsIndepSet I) (hne : I.Nonempty) :
    c * (Nat.card I : ℝ) < Nat.card (closed_neighbor_set H I) := by
  classical
  have hN_nonempty : (closed_neighbor_set H I).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, x, hx, Or.inl rfl⟩
  have hJ_ne_univ : (closed_neighbor_set H I)ᶜ ≠ Set.univ :=
    Set.compl_ne_univ.mpr hN_nonempty
  have hJ_min := hmin (closed_neighbor_set H I)ᶜ hJ_ne_univ
  have h_indep := indep_num_outside_closed_neighborhood_le H I hI
  have h_indep_real : ((H.induce (closed_neighbor_set H I)ᶜ).indepNum : ℝ) + (Nat.card I : ℝ) ≤ (H.indepNum : ℝ) := by
    exact_mod_cast h_indep
  have h_card_sum : (Nat.card ((closed_neighbor_set H I)ᶜ : Set V) : ℝ) + (Nat.card (closed_neighbor_set H I : Set V) : ℝ) = (Fintype.card V : ℝ) := by
    have : Nat.card ((closed_neighbor_set H I)ᶜ : Set V) + Nat.card (closed_neighbor_set H I : Set V) = Fintype.card V := by
      rw [add_comm, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      rw [Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
    exact_mod_cast this
  have h1 : c * ((H.induce (closed_neighbor_set H I)ᶜ).indepNum : ℝ) + c * (Nat.card I : ℝ) ≤ c * (H.indepNum : ℝ) := by
    calc c * ((H.induce (closed_neighbor_set H I)ᶜ).indepNum : ℝ) + c * (Nat.card I : ℝ)
      _ = c * (((H.induce (closed_neighbor_set H I)ᶜ).indepNum : ℝ) + (Nat.card I : ℝ)) := by ring
      _ ≤ c * (H.indepNum : ℝ) := by nlinarith
  linarith
