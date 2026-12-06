import AFTD.Prelude
import AFTD.Kb.Tcs.TransversalExposedRowsDisjointLeavesSaturationFormula
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.TransversalDisjointLeavesSaturationFormula

/-!
# transversal_hall_matched_disjoint_leaves_saturation

Topic: combinatorics   Node: 7d914267a035

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

If the exposed rows among a core satisfy Hall’s condition in the disjoint leaves, the transversal number is the leaf count plus the transversal number of the unexposed rows.
-/

open Finset in
open scoped Classical in
theorem transversal_hall_matched_disjoint_leaves_saturation {V : Type*} [Fintype V] [DecidableEq V]
    (F L : Finset (Finset V))
    (hF : ∀ E ∈ F, E.Nonempty) (hL : ∀ B ∈ L, B.Nonempty)
    (hdis : (L : Set (Finset V)).PairwiseDisjoint id)
    (hhall : ∀ T ⊆ F.filter (fun E => ∃ B ∈ L, ¬Disjoint E B),
        T.card ≤ (T.biUnion (fun E => L.filter (fun B => ¬Disjoint E B))).card) :
    finset_transversal_number (F ∪ L) =
      L.card + finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) := by
  have h_lower := transversal_disjoint_leaves_saturation_formula_lower_bound F L hF hL hdis
  have h_upper : finset_transversal_number (F ∪ L) ≤
      L.card + finset_transversal_number (F.filter (fun E => ∀ B ∈ L, Disjoint E B)) := by
    open Finset in
    let F_exp := F.filter (fun E => ∃ B ∈ L, ¬ Disjoint E B)
    let F_dis := F.filter (fun E => ∀ B ∈ L, Disjoint E B)
    let t : { E // E ∈ F_exp } → Finset (Finset V) :=
      fun E => L.filter (fun B => ¬ Disjoint (E : Finset V) B)
    have hall : ∀ s : Finset { E // E ∈ F_exp }, s.card ≤ (s.biUnion t).card := by
      intro s
      have inc : s.image Subtype.val ⊆ F_exp := by
        intro i hi
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact j.property
      have bound := hhall (s.image Subtype.val) inc
      simpa [t,Finset.image_biUnion, Finset.card_image_of_injective _ Subtype.val_injective] using bound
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
  exact le_antisymm h_upper h_lower
