import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsKIndependent
import AFTD.Kb.Tcs.SimpleGraphIsKIndependentEmpty
import AFTD.Kb.Tcs.SimpleGraphKIndependenceNumber
import AFTD.Kb.Tcs.SimpleGraphIsKIndependentIff

/-!
# bipartite_subcubic_dissociation_bound

Topic: graphs   Node: d67ef2ae85bd

Provenance: formalization of a published result. Source: arXiv:2612.26071 Lemma 2.1 and Lemma 2.2

For every finite connected subcubic bipartite graph G, the independence number α(G) is at least (5/8) diss(G) - 1/4, where diss(G) is the dissociation number (the 2-independence number).
-/

/-- For every finite connected subcubic bipartite graph G, α(G) ≥ (5/8) diss(G) - 1/4. -/
theorem bipartite_subcubic_dissociation_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v ≤ 3) (hbip : G.IsBipartite) :
    (5 / 8 : ℚ) * (simple_graph_k_independence_number G 2 : ℚ) - 1 / 4 ≤ (G.indepNum : ℚ) := by
  classical
  have hbd : BddAbove {n | ∃ I, simple_graph_is_k_independent G 2 I ∧ I.card = n} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro n ⟨I, -, rfl⟩
    exact Finset.card_le_card (Finset.subset_univ I)
  have hne : ({n | ∃ I, simple_graph_is_k_independent G 2 I ∧ I.card = n} : Set ℕ).Nonempty := by
    refine ⟨0, ∅, simple_graph_is_k_independent_empty G 2, rfl⟩
  have hmem := Nat.sSup_mem hne hbd
  obtain ⟨D, hDind, hDcard⟩ := hmem
  have hbound : 5 * D.card + 2 * G.edgeFinset.card ≤ 6 * Fintype.card V := by
    set B := Finset.univ \ D
    have hdisj : Disjoint D B := by
      simp [B, Finset.disjoint_left]
    have hunion : D ∪ B = Finset.univ := by
      ext x; simp [B]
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
    have hDle : ∑ v ∈ D, G.degree v ≤ D.card + ∑ v ∈ B, G.degree v := by
      have step1 : ∑ v ∈ D, G.degree v
          = (∑ v ∈ D, (D.filter (G.Adj v)).card)
            + ∑ v ∈ D, (B.filter (G.Adj v)).card := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => hsplit v
      have hsub1 : ∑ v ∈ D, (D.filter (G.Adj v)).card ≤ D.card := by
        have h1 : ∀ v ∈ D, (D.filter (G.Adj v)).card ≤ 1 := by
          intro v hv
          have := (simple_graph_is_k_independent_iff G 2 D).mp hDind v hv
          omega
        calc ∑ v ∈ D, (D.filter (G.Adj v)).card ≤ ∑ _v ∈ D, 1 :=
              Finset.sum_le_sum h1
          _ = D.card := by simp
      have hdouble : ∑ v ∈ D, (B.filter (G.Adj v)).card
          = ∑ w ∈ B, (D.filter (G.Adj w)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [G.adj_comm]
      have hsub2 : ∑ w ∈ B, (D.filter (G.Adj w)).card ≤ ∑ w ∈ B, G.degree w := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_le_card fun u hu => ?_
        simp only [Finset.mem_filter] at hu
        simp only [SimpleGraph.mem_neighborFinset]
        exact hu.2
      rw [step1, hdouble]
      exact add_le_add hsub1 hsub2
    have hBle : ∑ v ∈ B, G.degree v ≤ 3 * B.card := by
      calc ∑ v ∈ B, G.degree v ≤ ∑ _v ∈ B, 3 := Finset.sum_le_sum fun v _ => hdeg v
        _ = 3 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have h2e : 2 * G.edgeFinset.card ≤ D.card + 6 * B.card := by
      have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges G
      rw [hsumsplit] at hsum
      omega
    have hcardB : D.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    omega
  have halpha : Fintype.card V ≤ 2 * G.indepNum := by
    obtain ⟨s, t, hst⟩ := SimpleGraph.isBipartite_iff_exists_isBipartiteWith.mp hbip
    set T : Finset V := Finset.univ.filter (· ∈ t) with hTdef
    set S : Finset V := Finset.univ \ T with hSdef
    have hTind : G.IsIndepSet (T : Set V) := by
      intro u hu v hv hne hadj
      have hu' : u ∈ t := by simpa [hTdef] using hu
      have hv' : v ∈ t := by simpa [hTdef] using hv
      rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
      · exact Set.disjoint_left.mp hst.disjoint hus hu'
      · exact Set.disjoint_left.mp hst.disjoint hvs hv'
    have hSind : G.IsIndepSet (S : Set V) := by
      intro u hu v hv hne hadj
      have huS : u ∈ S := hu
      have hvS : v ∈ S := hv
      have huT : u ∉ T := by simpa [hSdef] using huS
      have hvT : v ∉ T := by simpa [hSdef] using hvS
      rcases hst.mem_of_adj hadj with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
      · exact hvT (by simp [hTdef, hvt])
      · exact huT (by simp [hTdef, hut])
    have hTcard : T.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hTind
    have hScard : S.card ≤ G.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hSind
    have hTS : T.card + S.card = Fintype.card V := by
      have hU : T ∪ S = Finset.univ := by simp [hSdef]
      have hd : Disjoint T S := by simp [hSdef, Finset.disjoint_left]
      rw [← Finset.card_union_of_disjoint hd, hU, Finset.card_univ]
    omega
  have hedges : Fintype.card V ≤ G.edgeFinset.card + 1 := by
    have h := SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one hconn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    have h2 : Fintype.card G.edgeSet = G.edgeFinset.card := SimpleGraph.card_edgeSet
    omega
  have hQ1 : (5 : ℚ) * (D.card : ℚ) + 2 * (G.edgeFinset.card : ℚ)
      ≤ 6 * (Fintype.card V : ℚ) := by exact_mod_cast hbound
  have hQ2 : (Fintype.card V : ℚ) ≤ (G.edgeFinset.card : ℚ) + 1 := by exact_mod_cast hedges
  have hQ3 : (Fintype.card V : ℚ) ≤ 2 * (G.indepNum : ℚ) := by exact_mod_cast halpha
  have hDd : (simple_graph_k_independence_number G 2 : ℚ) = (D.card : ℚ) := by
    rw [show simple_graph_k_independence_number G 2 = sSup _ from rfl, hDcard]
  rw [hDd]
  linarith
