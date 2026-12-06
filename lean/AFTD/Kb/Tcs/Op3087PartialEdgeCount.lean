import AFTD.Prelude
import AFTD.Kb.Tcs.IsIteratedK35Obstruction
import AFTD.Kb.Tcs.IsPriceEightBase
import AFTD.Kb.Tcs.C

/-!
# op_3087_partial_edge_count

Topic: graphs   Node: b673a290d343

Provenance: formalization of a published result. Source: arXiv:2611.26556: 'Edge cuts of bounded degree in sparse graphs'

Every iterated K_{3,5} obstruction satisfies 7|E(G)| = 15(n-2) + 8, where n is the number of vertices.
-/

open scoped Classical in
lemma op_3087_partial_edge_count_base_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V)
    (h : is_price_eight_base G a b) :
    ∑ v, (G.neighborFinset v).card = 28 := by
  rcases h with ⟨C, D, hCD, haC, haD, hbC, hbD, hab, hC, hD, huniv, hcases⟩
  have ha_notin : a ∉ insert b (C ∪ D) := by simp [haC, haD, hab]
  have hb_notin : b ∉ C ∪ D := by simp [hbC, hbD]
  have hCD_disj : Disjoint C D := hCD
  have h_sum : (∑ v, (G.neighborFinset v).card) =
      (G.neighborFinset a).card + (G.neighborFinset b).card +
      (∑ c ∈ C, (G.neighborFinset c).card) +
      (∑ d ∈ D, (G.neighborFinset d).card) := by
    rw [huniv, Finset.sum_insert ha_notin, Finset.sum_insert hb_notin,
      Finset.sum_union hCD_disj]
    omega
  rw [h_sum]
  rcases hcases with ⟨hNa, hNb, hNc, hNd⟩ | ⟨hNb, hNa, hNc, hNd⟩
  · rw [hNa, hNb, hC, hD]
    have h1 : ∀ c ∈ C, (G.neighborFinset c).card = 5 := by
      intro c hc
      rw [hNc c hc, Finset.card_insert_of_notMem haD, hD]
    have h2 : ∀ d ∈ D, (G.neighborFinset d).card = 3 := by
      intro d hd
      rw [hNd d hd, Finset.card_insert_of_notMem hbC, hC]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp [hC, hD]
  · rw [hNa, hNb, hC, hD]
    have h1 : ∀ c ∈ C, (G.neighborFinset c).card = 5 := by
      intro c hc
      rw [hNc c hc, Finset.card_insert_of_notMem hbD, hD]
    have h2 : ∀ d ∈ D, (G.neighborFinset d).card = 3 := by
      intro d hd
      rw [hNd d hd, Finset.card_insert_of_notMem haC, hC]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    simp [hC, hD]

open scoped Classical in
lemma op_3087_partial_edge_count_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, (G.neighborFinset v ∩ S).card =
    ∑ v : ↑(↑S : Set V), ((G.induce (↑S : Set V)).neighborFinset v).card := by
  rw [← Finset.sum_coe_sort S (fun v => (G.neighborFinset v ∩ S).card)]
  congr 1
  ext ⟨v, hv⟩
  have : ((G.induce (↑S : Set V)).neighborFinset ⟨v, hv⟩).map ⟨Subtype.val, Subtype.val_injective⟩ =
      G.neighborFinset v ∩ S := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_inter,
      SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj, Subtype.exists,
      exists_and_right, exists_eq_right]
    tauto
  rw [← this, Finset.card_map]

open scoped Classical in
lemma op_3087_partial_edge_count_diff_inter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, (G.neighborFinset v \ S).card =
    ∑ w ∈ (Finset.univ \ S), (G.neighborFinset w ∩ S).card := by
  have h1 : ∀ v ∈ S, (G.neighborFinset v \ S).card =
      ∑ w ∈ Finset.univ \ S, if G.Adj v w then 1 else 0 := by
    intro v _
    rw [Finset.sum_boole]
    congr 1
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      SimpleGraph.mem_neighborFinset]
    tauto
  have h2 : ∀ w ∈ Finset.univ \ S, (G.neighborFinset w ∩ S).card =
      ∑ v ∈ S, if G.Adj v w then 1 else 0 := by
    intro w _
    rw [Finset.sum_boole]
    congr 1
    ext v
    simp only [Finset.mem_inter, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    rw [G.adj_comm]
    tauto
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  exact Finset.sum_comm

open scoped Classical in
/-- OP-3087 (partial): Every iterated K_{3,5} obstruction satisfies 7|E(G)| = 15(n-2) + 8. -/
theorem op_3087_partial_edge_count
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V)
    (hG : is_iterated_k35_obstruction G a b) :
    7 * G.edgeFinset.card = 15 * (Fintype.card V - 2) + 8 := by
  rcases hG with ⟨V₀, ha, hb, hV₀_card, h_base, _, k, C, U, p, hp, hCU, hCU_card, hV₀_disj, h_disj, huniv, hG_C, hG_U⟩
  have h_disj_V₀ : Disjoint V₀ (Finset.biUnion Finset.univ (fun i => C i ∪ U i)) := by
    rw [Finset.disjoint_biUnion_right]
    intro i _
    exact (hV₀_disj i).symm
  have h_univ_diff : Finset.univ \ V₀ = Finset.biUnion Finset.univ (fun i => C i ∪ U i) := by
    ext x
    simp only [Finset.mem_sdiff, huniv, Finset.mem_union]
    have := Finset.disjoint_left.mp h_disj_V₀
    tauto
  have h_p_in_V₀ : ∀ i, p i ∈ V₀ := by
    intro i
    rcases hp i with h | h <;> simp [h, ha, hb]
  have h_disj_C_V₀ : ∀ i, Disjoint (C i) V₀ := by
    intro i; exact (Finset.disjoint_union_left.mp (hV₀_disj i)).1
  have h_disj_U_V₀ : ∀ i, Disjoint (U i) V₀ := by
    intro i; exact (Finset.disjoint_union_left.mp (hV₀_disj i)).2
  have h_p_notin_U : ∀ i, p i ∉ U i := by
    intro i
    have hd := Finset.disjoint_left.mp (h_disj_U_V₀ i)
    intro h
    exact hd h (h_p_in_V₀ i)
  have h_deg_C : ∀ i, ∀ c ∈ C i, G.degree c = 5 := by
    intro i c hc
    show (G.neighborFinset c).card = 5
    rw [hG_C i c hc, Finset.card_insert_of_notMem (h_p_notin_U i), (hCU_card i).2]
  have h_deg_U : ∀ i, ∀ u ∈ U i, G.degree u = 3 := by
    intro i u hu
    show (G.neighborFinset u).card = 3
    rw [hG_U i u hu, (hCU_card i).1]
  have h_sum_A : ∑ w ∈ Finset.biUnion Finset.univ (fun i => C i ∪ U i), G.degree w = k * 27 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => h_disj i j hij)]
    have h_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∑ w ∈ C i ∪ U i, G.degree w = 27 := by
      intro i _
      rw [Finset.sum_union (hCU i), Finset.sum_congr rfl (h_deg_C i), Finset.sum_congr rfl (h_deg_U i)]
      simp [(hCU_card i).1, (hCU_card i).2]
    rw [Finset.sum_congr rfl h_each]
    simp
  have h_inter_U : ∀ i, ∀ u ∈ U i, (G.neighborFinset u ∩ V₀).card = 0 := by
    intro i u hu
    rw [hG_U i u hu]
    rw [Finset.disjoint_iff_inter_eq_empty.mp (h_disj_C_V₀ i)]
    simp
  have h_inter_C : ∀ i, ∀ c ∈ C i, (G.neighborFinset c ∩ V₀).card = 1 := by
    intro i c hc
    rw [hG_C i c hc]
    have h_eq : (insert (p i) (U i)) ∩ V₀ = {p i} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      have hd := Finset.disjoint_left.mp (h_disj_U_V₀ i)
      constructor
      · rintro ⟨rfl | h, hx⟩
        · rfl
        · exact False.elim (hd h hx)
      · rintro rfl
        exact ⟨Or.inl rfl, h_p_in_V₀ i⟩
    rw [h_eq, Finset.card_singleton]
  have h_sum_inter_A : ∑ w ∈ Finset.biUnion Finset.univ (fun i => C i ∪ U i), (G.neighborFinset w ∩ V₀).card = k * 3 := by
    rw [Finset.sum_biUnion (fun i _ j _ hij => h_disj i j hij)]
    have h_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∑ w ∈ C i ∪ U i, (G.neighborFinset w ∩ V₀).card = 3 := by
      intro i _
      rw [Finset.sum_union (hCU i), Finset.sum_congr rfl (h_inter_C i), Finset.sum_congr rfl (h_inter_U i)]
      simp [(hCU_card i).1]
    rw [Finset.sum_congr rfl h_each]
    simp
  have h_base_28 : ∑ v ∈ V₀, (G.neighborFinset v ∩ V₀).card = 28 := by
    rw [op_3087_partial_edge_count_induce]
    exact op_3087_partial_edge_count_base_sum (G.induce (↑V₀ : Set V)) ⟨a, ha⟩ ⟨b, hb⟩ h_base
  have h_diff_3k : ∑ v ∈ V₀, (G.neighborFinset v \ V₀).card = k * 3 := by
    rw [op_3087_partial_edge_count_diff_inter, h_univ_diff, h_sum_inter_A]
  have h_sum_V₀ : ∑ v ∈ V₀, G.degree v = 28 + k * 3 := by
    have h_split : ∀ v ∈ V₀, G.degree v = (G.neighborFinset v ∩ V₀).card + (G.neighborFinset v \ V₀).card := by
      intro v _
      show (G.neighborFinset v).card = _
      rw [← Finset.card_inter_add_card_sdiff (G.neighborFinset v) V₀]
    rw [Finset.sum_congr rfl h_split, Finset.sum_add_distrib, h_base_28, h_diff_3k]
  have h_sum_all : ∑ v, G.degree v = 28 + k * 30 := by
    have h_split_univ : (∑ v, G.degree v) =
        (∑ v ∈ V₀, G.degree v) + ∑ w ∈ Finset.biUnion Finset.univ (fun i => C i ∪ U i), G.degree w := by
      rw [huniv, Finset.sum_union h_disj_V₀]
    rw [h_split_univ, h_sum_V₀, h_sum_A]
    omega
  have h_edges : 2 * G.edgeFinset.card = 28 + k * 30 := by
    rw [← G.sum_degrees_eq_twice_card_edges, h_sum_all]
  have h_bU : (Finset.biUnion (Finset.univ : Finset (Fin k)) (fun i => C i ∪ U i)).card = k * 7 := by
    rw [Finset.card_biUnion (fun i _ j _ hij => h_disj i j hij)]
    have h_each : ∀ i ∈ (Finset.univ : Finset (Fin k)), (C i ∪ U i).card = 7 := by
      intro i _
      rw [Finset.card_union_of_disjoint (hCU i)]
      rcases hCU_card i with ⟨_, _⟩
      omega
    rw [Finset.sum_congr rfl h_each]
    simp
  have h_card_univ : Fintype.card V = 8 + k * 7 := by
    have : (Finset.univ : Finset V).card = 8 + k * 7 := by
      rw [huniv, Finset.card_union_of_disjoint h_disj_V₀, hV₀_card, h_bU]
    exact this
  omega
