import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphKIndependenceNumber
import AFTD.Kb.Tcs.BipartiteSubcubicDissociationBound
import AFTD.Kb.Tcs.SimpleGraphIsKIndependent
import AFTD.Kb.Tcs.M

/-!
# bipartite_subcubic_tree_dissociation_extremal_sufficiency

Topic: graphs   Node: 1dec639740af

Provenance: helper lemma. arXiv:2612.26071 Lemma 2.2

If G is a finite subcubic tree with a perfect matching having a dissociation set D such that the induced subgraph G[D] is 1-regular, the complement V(G) \ D is independent, and every vertex of V(G) \ D has degree 3 in G, then α(G) = (5/8) diss(G) - 1/4.
-/

theorem bipartite_subcubic_tree_dissociation_extremal_sufficiency_indep_set_card_two_mul_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hM : ∃ M : G.Subgraph, M.IsPerfectMatching)
    (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    2 * I.card ≤ Fintype.card V := by
  obtain ⟨M, hM⟩ := hM
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose f hf using fun v => (hM v).exists
  have hadj : ∀ v, M.Adj v (f v) := fun v => (hf v)
  have hGad : ∀ v, G.Adj v (f v) := fun v => M.adj_sub (hadj v)
  have h_inv : ∀ v, f (f v) = v := by
    intro v
    have h1 := hadj v
    have h2 := hadj (f v)
    exact ((hM (f v)).unique (M.adj_symm h1) h2).symm
  have hinj : Function.Injective f := fun x y h => by
    have := congr_arg f h
    rwa [h_inv, h_inv] at this
  have hdisj : Disjoint I (I.map ⟨f, hinj⟩) := by
    rw [Finset.disjoint_left]
    intro x hx hmap
    rw [Finset.mem_map] at hmap
    obtain ⟨y, hy, rfl⟩ := hmap
    have hadj_y := hGad y
    exact hI hy hx hadj_y.ne hadj_y
  have hunion : I ∪ (I.map ⟨f, hinj⟩) ⊆ Finset.univ := Finset.subset_univ _
  have hcard := Finset.card_le_card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, ← two_mul] at hcard
  exact hcard

theorem bipartite_subcubic_tree_dissociation_extremal_sufficiency_indepNum_two_mul_le
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hM : ∃ M : G.Subgraph, M.IsPerfectMatching) :
    2 * G.indepNum ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have := bipartite_subcubic_tree_dissociation_extremal_sufficiency_indep_set_card_two_mul_le G hM s hs.isIndepSet
  rwa [hs.card_eq] at this

theorem bipartite_subcubic_tree_dissociation_extremal_sufficiency_card_eq
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htree : G.IsTree)
    (D : Finset V)
    (hreg : (G.induce (D : Set V)).IsRegularOfDegree 1)
    (hindep : G.IsIndepSet (Dᶜ : Set V))
    (hdeg3 : ∀ v ∈ Dᶜ, G.degree v = 3) :
    5 * D.card = 4 * Fintype.card V + 2 := by
  set B := Finset.univ \ D
  have hdisj : Disjoint D B := by simp [B, Finset.disjoint_left]
  have hunion : D ∪ B = Finset.univ := by ext x; simp [B]
  have hsplit : ∀ v : V, G.degree v =
      (D.filter (G.Adj v)).card + (B.filter (G.Adj v)).card := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have heq : G.neighborFinset v =
        (D.filter (G.Adj v)) ∪ (B.filter (G.Adj v)) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h
        by_cases hw : w ∈ D
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr ⟨by simp [B, hw], h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    rw [heq, Finset.card_union_of_disjoint]
    apply Finset.disjoint_left.mpr
    intro w hw1 hw2
    simp only [Finset.mem_filter] at hw1 hw2
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw2
    exact hw2.1 hw1.1
  have hsumsplit : ∑ v : V, G.degree v
      = (∑ v ∈ D, G.degree v) + (∑ v ∈ B, G.degree v) := by
    rw [← hunion, Finset.sum_union hdisj]
  have hD_deg : ∀ v ∈ D, (D.filter (G.Adj v)).card = 1 := by
    intro v hv
    have h1 := hreg ⟨v, hv⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩] at h1
    have heq : ((G.induce (D : Set V)).neighborFinset ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
        D.filter (G.Adj v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.comap_adj, Function.Embedding.coeFn_mk,
        Finset.mem_map, Finset.mem_filter]
      constructor
      · rintro ⟨⟨u, hu⟩, hadj, rfl⟩
        exact ⟨hu, hadj⟩
      · intro ⟨hw1, hw2⟩
        exact ⟨⟨w, hw1⟩, hw2, rfl⟩
    rwa [heq] at h1
  have hB_indep : ∀ w ∈ B, (B.filter (G.Adj w)).card = 0 := by
    intro w hw
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    simp only [B, Finset.mem_sdiff, Finset.mem_univ, true_and] at hw hu
    intro hadj
    exact hindep hw hu hadj.ne hadj
  have hB_deg : ∀ w ∈ B, (D.filter (G.Adj w)).card = 3 := by
    intro w hw
    have hs := hsplit w
    have hi := hB_indep w hw
    have hd3 : G.degree w = 3 := by
      apply hdeg3
      simpa [B] using hw
    omega
  have hdouble : ∑ v ∈ D, (B.filter (G.Adj v)).card
      = ∑ w ∈ B, (D.filter (G.Adj w)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [G.adj_comm]
  have hsumD : ∑ v ∈ D, G.degree v = D.card + 3 * B.card := by
    have step1 : ∑ v ∈ D, G.degree v
        = (∑ v ∈ D, (D.filter (G.Adj v)).card)
          + ∑ v ∈ D, (B.filter (G.Adj v)).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => hsplit v
    have s1 : ∑ v ∈ D, (D.filter (G.Adj v)).card = D.card := by
      calc ∑ v ∈ D, (D.filter (G.Adj v)).card = ∑ _v ∈ D, 1 :=
            Finset.sum_congr rfl hD_deg
        _ = D.card := by simp
    have s2 : ∑ v ∈ D, (B.filter (G.Adj v)).card = 3 * B.card := by
      rw [hdouble]
      calc ∑ w ∈ B, (D.filter (G.Adj w)).card = ∑ _w ∈ B, 3 :=
            Finset.sum_congr rfl hB_deg
        _ = 3 * B.card := by simp; ring
    rw [step1, s1, s2]
  have hsumB : ∑ v ∈ B, G.degree v = 3 * B.card := by
    calc ∑ v ∈ B, G.degree v = ∑ w ∈ B, ((D.filter (G.Adj w)).card + (B.filter (G.Adj w)).card) :=
          Finset.sum_congr rfl fun w _ => hsplit w
      _ = ∑ w ∈ B, (3 + 0) := Finset.sum_congr rfl fun w hw => by rw [hB_deg w hw, hB_indep w hw]
      _ = 3 * B.card := by simp; ring
  have hsumall : ∑ v : V, G.degree v = D.card + 6 * B.card := by
    rw [hsumsplit, hsumD, hsumB]
    omega
  have hhand : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
    SimpleGraph.sum_degrees_eq_twice_card_edges G
  have htree_edges := htree.card_edgeFinset
  have hcardB : D.card + B.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-- Sufficiency direction: a subcubic tree with a perfect matching and a dissociation set satisfying the three equality conditions achieves α(G) = (5/8) diss(G) - 1/4. -/
theorem bipartite_subcubic_tree_dissociation_extremal_sufficiency
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htree : G.IsTree) (hdeg : ∀ v, G.degree v ≤ 3)
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching)
    (D : Finset V) (hD : simple_graph_is_k_independent G 2 D)
    (hreg : (G.induce (D : Set V)).IsRegularOfDegree 1)
    (hindep : G.IsIndepSet (Dᶜ : Set V))
    (hdeg3 : ∀ v ∈ Dᶜ, G.degree v = 3) :
    (G.indepNum : ℚ) = (5 / 8 : ℚ) * (simple_graph_k_independence_number G 2 : ℚ) - 1 / 4 := by
  have hge : (5 / 8 : ℚ) * (simple_graph_k_independence_number G 2 : ℚ) - 1 / 4 ≤ (G.indepNum : ℚ) :=
    bipartite_subcubic_dissociation_bound G htree.1 hdeg htree.isBipartite
  have h_indep : 2 * G.indepNum ≤ Fintype.card V :=
    bipartite_subcubic_tree_dissociation_extremal_sufficiency_indepNum_two_mul_le G hM
  have h_D_card : 5 * D.card = 4 * Fintype.card V + 2 :=
    bipartite_subcubic_tree_dissociation_extremal_sufficiency_card_eq G htree D hreg hindep hdeg3
  have h_D_le_diss : D.card ≤ simple_graph_k_independence_number G 2 := by
    have hbd : BddAbove {n | ∃ I, simple_graph_is_k_independent G 2 I ∧ I.card = n} := by
      refine ⟨Fintype.card V, ?_⟩
      rintro n ⟨I, -, rfl⟩
      exact Finset.card_le_card (Finset.subset_univ I)
    have hmem : D.card ∈ {n | ∃ I, simple_graph_is_k_independent G 2 I ∧ I.card = n} := ⟨D, hD, rfl⟩
    exact le_csSup hbd hmem
  have hQ_indep : 2 * (G.indepNum : ℚ) ≤ (Fintype.card V : ℚ) := by exact_mod_cast h_indep
  have hQ_D : 5 * (D.card : ℚ) = 4 * (Fintype.card V : ℚ) + 2 := by exact_mod_cast h_D_card
  have hQ_diss : (D.card : ℚ) ≤ (simple_graph_k_independence_number G 2 : ℚ) := by exact_mod_cast h_D_le_diss
  have hle : (G.indepNum : ℚ) ≤ (5 / 8 : ℚ) * (simple_graph_k_independence_number G 2 : ℚ) - 1 / 4 := by
    linarith
  exact le_antisymm hle hge
