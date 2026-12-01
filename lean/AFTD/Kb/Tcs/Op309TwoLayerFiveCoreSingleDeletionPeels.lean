import AFTD.Prelude
import AFTD.Kb.Tcs.Op309GraphFourDegenerate
import AFTD.Kb.Tcs.C

/-!
# op309_two_layer_five_core_single_deletion_peels

Topic: graphs   Node: 5182a3688786

Provenance: helper lemma. OP-309 126-vertex canonical-quotient peeling experiment 42500.

In a finite graph with the specified connected degree-five and degree-six layers, deleting any one vertex makes it four-degenerate.
-/

lemma op309_two_layer_five_core_single_deletion_peels_exists_adj_of_reflTransGen {α : Type*} {R : α → α → Prop} {S : Set α} {u v : α}
    (h : Relation.ReflTransGen R u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, R a b := by
  induction h with
  | refl => exact (hv hu).elim
  | @tail b c _ hbc ih =>
    by_cases hb : b ∈ S
    · exact ⟨b, hb, c, hv, hbc⟩
    · exact ih hb

lemma op309_two_layer_five_core_single_deletion_peels_exists_adj_induce_of_preconnected {V : Type*} (G : SimpleGraph V) (s : Set V)
    (hconn : (G.induce s).Preconnected) {S : Set V} (hSs : S ⊆ s)
    (u : V) (hu : u ∈ S) (w : V) (hws : w ∈ s) (hw : w ∉ S) :
    ∃ a ∈ S, ∃ b ∈ s \ S, G.Adj a b := by
  have hu_sub : (⟨u, hSs hu⟩ : s) ∈ {x : s | (x : V) ∈ S} := hu
  have hw_sub : (⟨w, hws⟩ : s) ∉ {x : s | (x : V) ∈ S} := hw
  have hreach := hconn ⟨u, hSs hu⟩ ⟨w, hws⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  obtain ⟨⟨a, ha_s⟩, ha, ⟨b, hb_s⟩, hb, hadj⟩ :=
    op309_two_layer_five_core_single_deletion_peels_exists_adj_of_reflTransGen hreach hu_sub hw_sub
  exact ⟨a, ha, b, ⟨hb_s, hb⟩, (G.induce_adj.mp hadj)⟩

lemma op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_one {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} {w : V}
    (hw_adj : G.Adj v w) (hw_not : w ∉ S) :
    (S.filter (G.Adj v)).card + 1 ≤ (G.neighborFinset v).card := by
  have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hw_adj
  have hsub : S.filter (G.Adj v) ⊆ (G.neighborFinset v).erase w := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_erase] at hu ⊢
    refine ⟨?_, (G.mem_neighborFinset v u).mpr hu.2⟩
    rintro rfl
    exact hw_not hu.1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hw_mem] at hle
  have : 1 ≤ (G.neighborFinset v).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
  omega

lemma op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_two {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} {w₁ w₂ : V}
    (hne : w₁ ≠ w₂)
    (hw1_adj : G.Adj v w₁) (hw1_not : w₁ ∉ S)
    (hw2_adj : G.Adj v w₂) (hw2_not : w₂ ∉ S) :
    (S.filter (G.Adj v)).card + 2 ≤ (G.neighborFinset v).card := by
  have hw1_mem : w₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v w₁).mpr hw1_adj
  have hw2_mem : w₂ ∈ (G.neighborFinset v).erase w₁ := by
    rw [Finset.mem_erase]
    exact ⟨hne.symm, (G.mem_neighborFinset v w₂).mpr hw2_adj⟩
  have hsub : S.filter (G.Adj v) ⊆ ((G.neighborFinset v).erase w₁).erase w₂ := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_erase] at hu ⊢
    refine ⟨fun h => hw2_not (h ▸ hu.1), fun h => hw1_not (h ▸ hu.1), (G.mem_neighborFinset v u).mpr hu.2⟩
  have hle := Finset.card_le_card hsub
  have hpos : 0 < ((G.neighborFinset v).erase w₁).card := Finset.card_pos.mpr ⟨w₂, hw2_mem⟩
  rw [Finset.card_erase_of_mem hw2_mem] at hle
  rw [Finset.card_erase_of_mem hw1_mem] at hle hpos
  omega

lemma op309_two_layer_five_core_single_deletion_peels_ncard_neighborSet_eq_card {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = (G.neighborFinset v).card := by
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.neighborFinset_def]

lemma op309_two_layer_five_core_single_deletion_peels_four_deg_of_deg_in_S_le_four {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (S_W : Finset {v : V // v ≠ x})
    (v : {v : V // v ≠ x}) (hv : v ∈ S_W)
    (hdeg : ((S_W.image Subtype.val).filter (G.Adj v.val)).card ≤ 4) :
    ∃ v_W ∈ S_W, ∃ T : Finset {v : V // v ≠ x},
      T.card ≤ 4 ∧ ∀ w ∈ S_W, (G.induce {v | v ≠ x}).Adj v_W w → w ∈ T := by
  have : DecidableRel (G.induce {v | v ≠ x}).Adj := fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
  refine ⟨v, hv, S_W.filter ((G.induce {v | v ≠ x}).Adj v), ?_, ?_⟩
  · have hinj : Function.Injective (Subtype.val : {v : V // v ≠ x} → V) := Subtype.val_injective
    have hsub : (S_W.filter ((G.induce {v | v ≠ x}).Adj v)).image Subtype.val ⊆
        (S_W.image Subtype.val).filter (G.Adj v.val) := by
      intro y hy
      simp only [Finset.mem_image, Finset.mem_filter] at hy ⊢
      obtain ⟨w, ⟨hwS, hwadj⟩, rfl⟩ := hy
      refine ⟨⟨w, hwS, rfl⟩, ?_⟩
      exact G.induce_adj.mp hwadj
    rw [← Finset.card_image_of_injective _ hinj]
    exact le_trans (Finset.card_le_card hsub) hdeg
  · intro w hw hadj
    exact Finset.mem_filter.mpr ⟨hw, hadj⟩

theorem op309_two_layer_five_core_single_deletion_peels
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    Disjoint A B → A ∪ B = Finset.univ →
    A.Nonempty → B.Nonempty →
    (G.induce {v | v ∈ A}).Preconnected →
    (G.induce {v | v ∈ B}).Preconnected →
    (∀ v ∈ A, (G.neighborSet v).ncard ≤ 5) →
    (∀ v ∈ B, (G.neighborSet v).ncard ≤ 6) →
    (∀ v ∈ B, ∃ a ∈ A, G.Adj v a) →
    (∃ v ∈ B, ∃ a ∈ A, ∃ b ∈ A,
      a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    ∀ x : V, op309_graph_four_degenerate (G.induce {v | v ≠ x}) := by
  intro hAB_disj hAB_union _hA_nonempty _hB_nonempty hA_conn hB_conn hA_deg hB_deg hB_to_A hB_two_A x S_W hSW
  let S := S_W.image Subtype.val
  have hS_ne : S.Nonempty := hSW.image _
  have hx_not_S : x ∉ S := by
    intro hx
    simp only [S, Finset.mem_image] at hx
    obtain ⟨w, _, hw⟩ := hx
    exact w.property hw
  have hA_bound : ∀ v ∈ A, (G.neighborFinset v).card ≤ 5 := by
    intro v hv
    rw [← op309_two_layer_five_core_single_deletion_peels_ncard_neighborSet_eq_card G v]
    exact hA_deg v hv
  have hB_bound : ∀ v ∈ B, (G.neighborFinset v).card ≤ 6 := by
    intro v hv
    rw [← op309_two_layer_five_core_single_deletion_peels_ncard_neighborSet_eq_card G v]
    exact hB_deg v hv
  by_cases hSA : (S ∩ A).Nonempty
  · by_cases hSA_all : A ⊆ S
    · have hx_not_A : x ∉ A := fun h => hx_not_S (hSA_all h)
      have hx_B : x ∈ B := by
        have : x ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_univ x
        simp only [Finset.mem_union] at this
        exact this.resolve_left hx_not_A
      obtain ⟨a, ha_A, ha_adj⟩ := hB_to_A x hx_B
      have ha_S : a ∈ S := hSA_all ha_A
      have hdeg : (S.filter (G.Adj a)).card ≤ 4 := by
        have hle := op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_one G (G.adj_symm ha_adj) hx_not_S
        have h5 := hA_bound a ha_A
        omega
      obtain ⟨v_W, hv_W, rfl⟩ := Finset.mem_image.mp ha_S
      exact op309_two_layer_five_core_single_deletion_peels_four_deg_of_deg_in_S_le_four G x S_W v_W hv_W hdeg
    · obtain ⟨w, hw_A, hw_not_S⟩ : ∃ w ∈ A, w ∉ S := by
        contrapose! hSA_all
        exact hSA_all
      obtain ⟨u, hu_SA⟩ := hSA
      have hu_S : u ∈ S := (Finset.mem_inter.mp hu_SA).1
      have hu_A : u ∈ A := (Finset.mem_inter.mp hu_SA).2
      have hset_sub : ((S ∩ A : Finset V) : Set V) ⊆ {v | v ∈ A} := by
        intro y hy
        rw [Finset.mem_coe, Finset.mem_inter] at hy
        exact hy.2
      have hu_mem : u ∈ ((S ∩ A : Finset V) : Set V) := by
        rw [Finset.mem_coe]
        exact hu_SA
      have hw_not : w ∉ ((S ∩ A : Finset V) : Set V) := by
        intro h
        rw [Finset.mem_coe, Finset.mem_inter] at h
        exact hw_not_S h.1
      obtain ⟨a, ha_mem, b, hb_mem, hadj⟩ :=
        op309_two_layer_five_core_single_deletion_peels_exists_adj_induce_of_preconnected G {v | v ∈ A} hA_conn hset_sub
          u hu_mem w (by exact hw_A) hw_not
      rw [Finset.mem_coe, Finset.mem_inter] at ha_mem
      have ha_S : a ∈ S := ha_mem.1
      have ha_A : a ∈ A := ha_mem.2
      have hb_not_S : b ∉ S := by
        intro hb_S
        apply hb_mem.2
        rw [Finset.mem_coe, Finset.mem_inter]
        exact ⟨hb_S, hb_mem.1⟩
      have hdeg : (S.filter (G.Adj a)).card ≤ 4 := by
        have hle := op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_one G hadj hb_not_S
        have h5 := hA_bound a ha_A
        omega
      obtain ⟨v_W, hv_W, rfl⟩ := Finset.mem_image.mp ha_S
      exact op309_two_layer_five_core_single_deletion_peels_four_deg_of_deg_in_S_le_four G x S_W v_W hv_W hdeg
  · have hS_sub_B : S ⊆ B := by
      intro y hy
      have : y ∈ A ∪ B := by rw [hAB_union]; exact Finset.mem_univ y
      simp only [Finset.mem_union] at this
      cases this with
      | inl hyA =>
        exfalso
        exact hSA ⟨y, Finset.mem_inter.mpr ⟨hy, hyA⟩⟩
      | inr hyB => exact hyB
    by_cases hSB_all : B ⊆ S
    · obtain ⟨v, hv_B, a, ha_A, b, hb_A, hne, hva, hvb⟩ := hB_two_A
      have hv_S : v ∈ S := hSB_all hv_B
      have ha_not_S : a ∉ S := fun h => hSA ⟨a, Finset.mem_inter.mpr ⟨h, ha_A⟩⟩
      have hb_not_S : b ∉ S := fun h => hSA ⟨b, Finset.mem_inter.mpr ⟨h, hb_A⟩⟩
      have hdeg : (S.filter (G.Adj v)).card ≤ 4 := by
        have hle := op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_two G hne hva ha_not_S hvb hb_not_S
        have h6 := hB_bound v hv_B
        omega
      obtain ⟨v_W, hv_W, rfl⟩ := Finset.mem_image.mp hv_S
      exact op309_two_layer_five_core_single_deletion_peels_four_deg_of_deg_in_S_le_four G x S_W v_W hv_W hdeg
    · obtain ⟨w, hw_B, hw_not_S⟩ : ∃ w ∈ B, w ∉ S := by
        contrapose! hSB_all
        exact hSB_all
      obtain ⟨u, hu_S⟩ := hS_ne
      have hu_B : u ∈ B := hS_sub_B hu_S
      have hset_sub : (S : Set V) ⊆ {v | v ∈ B} := by
        intro y hy
        rw [Finset.mem_coe] at hy
        exact hS_sub_B hy
      have hu_mem : u ∈ (S : Set V) := by rw [Finset.mem_coe]; exact hu_S
      have hw_not : w ∉ (S : Set V) := by rw [Finset.mem_coe]; exact hw_not_S
      obtain ⟨v, hv_mem, w', hw'_mem, hadj_w'⟩ :=
        op309_two_layer_five_core_single_deletion_peels_exists_adj_induce_of_preconnected G {v | v ∈ B} hB_conn hset_sub
          u hu_mem w (by exact hw_B) hw_not
      rw [Finset.mem_coe] at hv_mem
      have hv_S : v ∈ S := hv_mem
      have hv_B : v ∈ B := hS_sub_B hv_S
      have hw'_B : w' ∈ B := hw'_mem.1
      have hw'_not_S : w' ∉ S := by rw [← Finset.mem_coe]; exact hw'_mem.2
      obtain ⟨a, ha_A, hva⟩ := hB_to_A v hv_B
      have ha_not_S : a ∉ S := fun h => hSA ⟨a, Finset.mem_inter.mpr ⟨h, ha_A⟩⟩
      have hne : w' ≠ a := by
        rintro rfl
        exact Finset.disjoint_iff_ne.mp hAB_disj _ ha_A _ hw'_B rfl
      have hdeg : (S.filter (G.Adj v)).card ≤ 4 := by
        have hle := op309_two_layer_five_core_single_deletion_peels_card_filter_adj_le_sub_two G hne hadj_w' hw'_not_S hva ha_not_S
        have h6 := hB_bound v hv_B
        omega
      obtain ⟨v_W, hv_W, rfl⟩ := Finset.mem_image.mp hv_S
      exact op309_two_layer_five_core_single_deletion_peels_four_deg_of_deg_in_S_le_four G x S_W v_W hv_W hdeg
