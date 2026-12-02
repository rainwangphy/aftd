import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIsDCut
import AFTD.Kb.Tcs.GraphIsDImmune
import AFTD.Kb.Tcs.GraphHasDCut

/-!
# two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed

Topic: graphs   Node: e31316615b36

Provenance: helper lemma. Original step toward OP-2092, Question 1 of arXiv:2611.26556.

If a finite simple graph has no 2-cut whose chosen shore avoids a given set of at least five vertices, completing all edges inside the set produces a 2-immune graph.
-/

open Classical in
lemma two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_cut_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G1 G2 : SimpleGraph V} (h : G1 ≤ G2) {d : ℕ} {A : Finset V}
    (hcut : graph_is_d_cut G2 d A) : graph_is_d_cut G1 d A := by
  rcases hcut with ⟨hne, hcne, h1, h2⟩
  refine ⟨hne, hcne, ?_, ?_⟩
  · intro u hu
    have hsub : G1.neighborFinset u \ A ⊆ G2.neighborFinset u \ A := by
      intro x hx
      simp only [Finset.mem_sdiff] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact h hx.1
    exact le_trans (Finset.card_le_card hsub) (h1 u hu)
  · intro v hv
    have hsub : G1.neighborFinset v ∩ A ⊆ G2.neighborFinset v ∩ A := by
      intro x hx
      simp only [Finset.mem_inter] at hx ⊢
      refine ⟨?_, hx.2⟩
      rw [SimpleGraph.mem_neighborFinset] at hx ⊢
      exact h hx.1
    exact le_trans (Finset.card_le_card hsub) (h2 v hv)

open Classical in
lemma two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_cut_compl_imp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d : ℕ) {A : Finset V}
    (hcut : graph_is_d_cut G d A) : graph_is_d_cut G d Aᶜ := by
  have hcomplcompl : Aᶜᶜ = A := compl_compl A
  rcases hcut with ⟨hne, hcne, h1, h2⟩
  refine ⟨hcne, ?_, ?_, ?_⟩
  · rwa [hcomplcompl]
  · intro u hu
    have heq : G.neighborFinset u \ Aᶜ = G.neighborFinset u ∩ A := by
      ext x; simp
    rw [heq]
    exact h2 u hu
  · intro v hv
    rw [hcomplcompl] at hv
    have heq : G.neighborFinset v ∩ Aᶜ = G.neighborFinset v \ A := by
      ext x; simp
    rw [heq]
    exact h1 v hv

open Classical in
lemma two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_sub_neighbor_outside {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) (S : Finset V) (A : Finset V)
    (hAdj : ∀ u ∈ S ∩ A, ∀ w ∈ S ∩ Aᶜ, G'.Adj u w)
    {u : V} (hu : u ∈ S ∩ A) :
    S ∩ Aᶜ ⊆ G'.neighborFinset u \ A := by
  intro w hw
  simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
  refine ⟨hAdj u hu w hw, ?_⟩
  rw [Finset.mem_inter, Finset.mem_compl] at hw
  exact hw.2

open Classical in
lemma two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_sub_neighbor_inside {V : Type*} [Fintype V] [DecidableEq V]
    (G' : SimpleGraph V) (S : Finset V) (A : Finset V)
    (hAdj : ∀ v ∈ S ∩ Aᶜ, ∀ z ∈ S ∩ A, G'.Adj v z)
    {v : V} (hv : v ∈ S ∩ Aᶜ) :
    S ∩ A ⊆ G'.neighborFinset v ∩ A := by
  intro z hz
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
  refine ⟨hAdj v hv z hz, ?_⟩
  rw [Finset.mem_inter] at hz
  exact hz.2

open scoped Classical in
theorem two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (sz : 5≤S.card)
    (lock : ∀ T : Finset V, Disjoint S T → ¬graph_is_d_cut G 2 T) :
    graph_is_d_immune (G ⊔ (⊤ : SimpleGraph V).between (↑S : Set V) (↑S : Set V)) 2 := by
  classical
  rw [graph_is_d_immune, graph_has_d_cut]
  rintro ⟨A, hcut⟩
  have hcutG : graph_is_d_cut G 2 A :=
    two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_cut_of_le le_sup_left hcut
  have hsplit : S.card = (S ∩ A).card + (S ∩ Aᶜ).card := by
    have hsdiff : S \ A = S ∩ Aᶜ := by ext x; simp
    rw [← hsdiff, ← Finset.card_inter_add_card_sdiff S A]
  let G' := G ⊔ (⊤ : SimpleGraph V).between (↑S : Set V) (↑S : Set V)
  have hAdj_out : ∀ u ∈ S ∩ A, ∀ w ∈ S ∩ Aᶜ, G'.Adj u w := by
    intro u hu w hw
    simp only [Finset.mem_inter, Finset.mem_compl] at hu hw
    right
    simp only [SimpleGraph.between]
    refine ⟨fun hwu => hw.2 (hwu ▸ hu.2), Or.inl ⟨hu.1, hw.1⟩⟩
  have hAdj_in : ∀ v ∈ S ∩ Aᶜ, ∀ z ∈ S ∩ A, G'.Adj v z := by
    intro v hv z hz
    simp only [Finset.mem_inter, Finset.mem_compl] at hv hz
    right
    simp only [SimpleGraph.between]
    refine ⟨fun hzv => hv.2 (hzv ▸ hz.2), Or.inl ⟨hv.1, hz.1⟩⟩
  by_cases hSA : (S ∩ A).Nonempty
  · by_cases hSAc : (S ∩ Aᶜ).Nonempty
    · obtain ⟨u, hu⟩ := hSA
      obtain ⟨v, hv⟩ := hSAc
      have h1 := hcut.2.2.1 u (Finset.mem_inter.mp hu).2
      have h2 := hcut.2.2.2 v (Finset.mem_inter.mp hv).2
      have c1 : (S ∩ Aᶜ).card ≤ 2 :=
        le_trans (Finset.card_le_card
          (two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_sub_neighbor_outside G' S A hAdj_out hu)) h1
      have c2 : (S ∩ A).card ≤ 2 :=
        le_trans (Finset.card_le_card
          (two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_sub_neighbor_inside G' S A hAdj_in hv)) h2
      have : (S ∩ A).card + (S ∩ Aᶜ).card ≤ 4 := add_le_add c2 c1
      omega
    · have hdisj : Disjoint S Aᶜ := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        exact Finset.not_nonempty_iff_eq_empty.mp hSAc
      exact lock Aᶜ hdisj
        (two_cut_free_off_a_core_becomes_immune_when_the_core_is_completed_cut_compl_imp G 2 hcutG)
  · have hdisj : Disjoint S A := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      exact Finset.not_nonempty_iff_eq_empty.mp hSA
    exact lock A hdisj hcutG
