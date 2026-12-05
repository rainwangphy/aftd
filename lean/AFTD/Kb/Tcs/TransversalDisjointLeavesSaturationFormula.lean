import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.M

/-!
# transversal_disjoint_leaves_saturation_formula

Topic: combinatorics   Node: ed3a26cb259a

Provenance: helper lemma. Finite-core feasibility transfer toward OP-2846, arXiv:2612.00371; computation 51762.

Let F be a finite family of nonempty core rows and L a pairwise-disjoint family of nonempty leaves. If every core row meeting a leaf meets at least |F| leaves, then the transversal number of F union L equals |L| plus the transversal number of the core rows disjoint from every leaf. Rows shared by F and L are permitted.
-/

open scoped Classical
open Finset

lemma transversal_disjoint_leaves_saturation_formula_lower_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (F L : Finset (Finset V))
    (hF : ∀ E ∈ F, E.Nonempty) (hL : ∀ B ∈ L, B.Nonempty)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id) :
    L.card + finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) ≤
      finset_transversal_number (F ∪ L) := by
  have hFL : ∀ S ∈ F ∪ L, S.Nonempty := by
    intro S hS
    rw [mem_union] at hS
    rcases hS with hS | hS
    · exact hF S hS
    · exact hL S hS
  have hS_nonempty : { k : ℕ | ∃ T : Finset V, (∀ S ∈ F ∪ L, (T ∩ S).Nonempty) ∧ T.card = k }.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro S hS
    rw [Finset.univ_inter]
    exact hFL S hS
  obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem hS_nonempty
  have htau : finset_transversal_number (F ∪ L) = T.card := hTcard.symm
  rw [htau]
  let U := L.biUnion id
  have h_dec : (T ∩ U) ∪ (T \ U) = T := by
    ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have h_split : T.card = (T ∩ U).card + (T \ U).card := by
    conv_lhs => rw [← h_dec]
    exact card_union_of_disjoint (disjoint_sdiff_self_right.mono_left inter_subset_right)
  rw [h_split]
  apply add_le_add
  · have h_biUnion : T ∩ U = L.biUnion (fun B => T ∩ B) := by
      ext x
      simp only [U, mem_inter, mem_biUnion, id]
      constructor
      · rintro ⟨hxT, B, hBL, hxB⟩
        exact ⟨B, hBL, hxT, hxB⟩
      · rintro ⟨B, hBL, hxT, hxB⟩
        exact ⟨hxT, B, hBL, hxB⟩
    rw [h_biUnion]
    have h_pairwise : (L : Set (Finset V)).PairwiseDisjoint (fun B => T ∩ B) := by
      intro B1 h1 B2 h2 hne
      have := hdis h1 h2 hne
      exact Disjoint.mono inter_subset_right inter_subset_right this
    rw [card_biUnion h_pairwise]
    have h_ge_one : ∀ B ∈ L, 1 ≤ (T ∩ B).card := by
      intro B hB
      have hTB := hT B (mem_union_right F hB)
      exact Finset.Nonempty.card_pos hTB
    calc L.card = ∑ B ∈ L, 1 := card_eq_sum_ones L
      _ ≤ ∑ B ∈ L, (T ∩ B).card := sum_le_sum h_ge_one
  · unfold finset_transversal_number
    apply Nat.sInf_le
    refine ⟨T \ U, ?_, rfl⟩
    intro E hE
    rw [mem_filter] at hE
    rcases hE with ⟨hEF, hEdis⟩
    have hTE := hT E (mem_union_left L hEF)
    rcases hTE with ⟨x, hxTE⟩
    rw [mem_inter] at hxTE
    have hxU : x ∉ U := by
      simp only [U, mem_biUnion, id, not_exists, not_and]
      intro B hBL
      exact disjoint_left.mp (hEdis B hBL) hxTE.2
    refine ⟨x, ?_⟩
    rw [mem_inter, mem_sdiff]
    exact ⟨⟨hxTE.1, hxU⟩, hxTE.2⟩

lemma transversal_disjoint_leaves_saturation_formula_upper_bound
    {V : Type*} [Fintype V] [DecidableEq V]
    (F L : Finset (Finset V))
    (hF : ∀ E ∈ F, E.Nonempty) (hL : ∀ B ∈ L, B.Nonempty)
    (hsat : ∀ E ∈ F, (∃ B ∈ L, ¬ Disjoint E B) →
      F.card ≤ (L.filter (fun B => ¬ Disjoint E B)).card) :
    finset_transversal_number (F ∪ L) ≤
      L.card + finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) := by
  let F_exp := F.filter (fun E => ∃ B ∈ L, ¬ Disjoint E B)
  let F_dis := F.filter (fun E => ∀ B ∈ L, Disjoint E B)
  let t : { E // E ∈ F_exp } → Finset (Finset V) :=
    fun E => L.filter (fun B => ¬ Disjoint (E : Finset V) B)
  have hall : ∀ s : Finset { E // E ∈ F_exp }, s.card ≤ (s.biUnion t).card := by
    intro s
    by_cases hs : s.Nonempty
    · rcases hs with ⟨⟨E, hE⟩, hmem⟩
      have hE_prop := mem_filter.mp hE
      have hE_sat := hsat E hE_prop.1 hE_prop.2
      have hsub : t ⟨E, hE⟩ ⊆ s.biUnion t := subset_biUnion_of_mem t hmem
      have hcard_t : s.card ≤ (t ⟨E, hE⟩).card := by
        calc s.card ≤ F_exp.card := by
               have : (s.image Subtype.val).card ≤ F_exp.card := by
                 apply card_le_card
                 intro x hx
                 rw [mem_image] at hx
                 rcases hx with ⟨⟨y, hy⟩, _, rfl⟩
                 exact hy
               rw [card_image_of_injective s Subtype.coe_injective] at this
               exact this
             _ ≤ F.card := card_le_card (filter_subset _ _)
             _ ≤ (t ⟨E, hE⟩).card := hE_sat
      exact le_trans hcard_t (card_le_card hsub)
    · rw [nonempty_iff_ne_empty, not_not] at hs
      rw [hs, card_empty]
      exact Nat.zero_le _
  obtain ⟨f, hinj, hf_raw⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hf : ∀ E, f E ∈ L ∧ ¬ Disjoint (E : Finset V) (f E) := by
    intro E
    have := hf_raw E
    simp only [t, mem_filter] at this
    exact this
  have h_f_inter : ∀ E : { E // E ∈ F_exp }, ((E : Finset V) ∩ f E).Nonempty := by
    intro E
    have hfE := (hf E).2
    rw [disjoint_iff_inter_eq_empty] at hfE
    exact nonempty_iff_ne_empty.mpr hfE
  choose v hv using h_f_inter
  let M : Finset (Finset V) := (Finset.univ : Finset { E // E ∈ F_exp }).image f
  have hM_sub : M ⊆ L := by
    intro B hB
    rw [mem_image] at hB
    rcases hB with ⟨E, _, rfl⟩
    exact (hf E).1
  have hM_card : M.card = F_exp.card := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe]
  have h_w_ex : ∀ B : { B // B ∈ L \ M }, (B : Finset V).Nonempty := by
    rintro ⟨B, hB⟩
    rw [mem_sdiff] at hB
    exact hL B hB.1
  choose w hw using h_w_ex
  have hF_dis_ne : ∀ S ∈ F_dis, S.Nonempty := fun E hE => hF E (mem_filter.mp hE).1
  have hS_dis_nonempty : { k : ℕ | ∃ T : Finset V, (∀ S ∈ F_dis, (T ∩ S).Nonempty) ∧ T.card = k }.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro S hS
    rw [Finset.univ_inter]
    exact hF_dis_ne S hS
  obtain ⟨T_dis, hT_dis, hT_dis_card⟩ := Nat.sInf_mem hS_dis_nonempty
  let T1 : Finset V := (Finset.univ : Finset { E // E ∈ F_exp }).image v
  let T2 : Finset V := (Finset.univ : Finset { B // B ∈ L \ M }).image w
  let TL : Finset V := T1 ∪ T2
  let T : Finset V := TL ∪ T_dis
  have hT_card : T.card ≤ L.card + finset_transversal_number F_dis := by
    have h1 : T.card ≤ TL.card + T_dis.card := card_union_le TL T_dis
    have h2 : TL.card ≤ T1.card + T2.card := card_union_le T1 T2
    have h3 : T1.card ≤ F_exp.card := by
      calc T1.card ≤ (Finset.univ : Finset { E // E ∈ F_exp }).card := card_image_le
        _ = F_exp.card := by rw [card_univ, Fintype.card_coe]
    have h4 : T2.card ≤ (L \ M).card := by
      calc T2.card ≤ (Finset.univ : Finset { B // B ∈ L \ M }).card := card_image_le
        _ = (L \ M).card := by rw [card_univ, Fintype.card_coe]
    have h5 : (L \ M).card + M.card = L.card := card_sdiff_add_card_eq_card hM_sub
    have h_tau_dis : finset_transversal_number F_dis = T_dis.card := hT_dis_card.symm
    rw [h_tau_dis]
    omega
  have hT_hits : ∀ S ∈ F ∪ L, (T ∩ S).Nonempty := by
    intro S hS
    rw [mem_union] at hS
    rcases hS with hSF | hSL
    · -- S ∈ F
      by_cases hSexp : S ∈ F_exp
      · let E : { E // E ∈ F_exp } := ⟨S, hSexp⟩
        have hvE := hv E
        rw [mem_inter] at hvE
        refine ⟨v E, ?_⟩
        rw [mem_inter]
        refine ⟨?_, hvE.1⟩
        apply mem_union_left
        apply mem_union_left
        apply mem_image_of_mem
        exact mem_univ E
      · have hSdis : S ∈ F_dis := by
          rw [mem_filter] at hSexp ⊢
          refine ⟨hSF, ?_⟩
          intro B hBL
          by_contra h_not_dis
          exact hSexp ⟨hSF, ⟨B, hBL, h_not_dis⟩⟩
        have hTdisS := hT_dis S hSdis
        rcases hTdisS with ⟨x, hx⟩
        rw [mem_inter] at hx
        refine ⟨x, ?_⟩
        rw [mem_inter]
        exact ⟨mem_union_right _ hx.1, hx.2⟩
    · -- S ∈ L
      by_cases hSM : S ∈ M
      · rw [mem_image] at hSM
        rcases hSM with ⟨E, _, hfE⟩
        have hvE := hv E
        rw [mem_inter] at hvE
        refine ⟨v E, ?_⟩
        rw [mem_inter]
        refine ⟨?_, by rw [← hfE]; exact hvE.2⟩
        apply mem_union_left
        apply mem_union_left
        apply mem_image_of_mem
        exact mem_univ E
      · have hS_sdiff : S ∈ L \ M := mem_sdiff.mpr ⟨hSL, hSM⟩
        let B : { B // B ∈ L \ M } := ⟨S, hS_sdiff⟩
        have hwB := hw B
        refine ⟨w B, ?_⟩
        rw [mem_inter]
        refine ⟨?_, hwB⟩
        apply mem_union_left
        apply mem_union_right
        apply mem_image_of_mem
        exact mem_univ B
  unfold finset_transversal_number
  exact le_trans (Nat.sInf_le ⟨T, hT_hits, rfl⟩) hT_card

open scoped Classical in
theorem transversal_disjoint_leaves_saturation_formula {V : Type*} [Fintype V] [DecidableEq V]
    (F L : Finset (Finset V))
    (hF : ∀ E ∈ F, E.Nonempty) (hL : ∀ B ∈ L, B.Nonempty)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id)
    (hsat : ∀ E ∈ F, (∃ B ∈ L, ¬ Disjoint E B) →
      F.card ≤ (L.filter (fun B => ¬ Disjoint E B)).card) :
    finset_transversal_number (F ∪ L) =
      L.card + finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) := by
  exact le_antisymm
    (transversal_disjoint_leaves_saturation_formula_upper_bound F L hF hL hsat)
    (transversal_disjoint_leaves_saturation_formula_lower_bound F L hF hL hdis)
