import AFTD.Prelude
import AFTD.Kb.Tcs.FinsetTransversalNumber

/-!
# finset_transversal_number_disjoint_union

Topic: combinatorics   Node: e1a00aa2997d

Provenance: helper lemma. Disjoint-component multiplicativity in arXiv:2612.00371, used to reduce the two-list deletion problem to connected families.

When every list is nonempty and every list in F is disjoint from every list in G, the transversal number of their union is the sum of their transversal numbers.
-/

theorem finset_transversal_number_disjoint_union {V : Type*} [Fintype V] [DecidableEq V]
    (F G : Finset (Finset V))
    (hnonempty : ∀ E ∈ F ∪ G, E.Nonempty)
    (hdisjoint : ∀ A ∈ F, ∀ B ∈ G, Disjoint A B) :
    finset_transversal_number (F ∪ G) = finset_transversal_number F + finset_transversal_number G := by
  classical
  unfold finset_transversal_number
  set SF : Set ℕ := {k : ℕ | ∃ T : Finset V, (∀ S ∈ F, (T ∩ S).Nonempty) ∧ T.card = k} with hSF
  set SG : Set ℕ := {k : ℕ | ∃ T : Finset V, (∀ S ∈ G, (T ∩ S).Nonempty) ∧ T.card = k} with hSG
  set SU : Set ℕ := {k : ℕ | ∃ T : Finset V, (∀ S ∈ F ∪ G, (T ∩ S).Nonempty) ∧ T.card = k} with hSU
  let U : Finset V := F.biUnion id
  let W : Finset V := G.biUnion id
  have hFU : ∀ S ∈ F, S ⊆ U := fun S hS => Finset.subset_biUnion_of_mem (id : Finset V → Finset V) hS
  have hGW : ∀ S ∈ G, S ⊆ W := fun S hS => Finset.subset_biUnion_of_mem (id : Finset V → Finset V) hS
  have hUW : Disjoint U W := by
    rw [Finset.disjoint_biUnion_left]
    intro A hA
    rw [Finset.disjoint_biUnion_right]
    intro B hB
    exact hdisjoint A hA B hB
  have restrict : ∀ (C : Finset (Finset V)) (T X : Finset V),
      (∀ S ∈ C, S ⊆ X) → (∀ S ∈ C, (T ∩ S).Nonempty) → (∀ S ∈ C, ((T ∩ X) ∩ S).Nonempty) := by
    intro C T X hsub hT S hS
    obtain ⟨x, hx⟩ := hT S hS
    obtain ⟨hxT, hxS⟩ := Finset.mem_inter.mp hx
    exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxT, hsub S hS hxS⟩, hxS⟩⟩
  have hFne : SF.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro S hS
    rw [Finset.univ_inter]
    exact hnonempty S (Finset.mem_union_left G hS)
  have hGne : SG.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro S hS
    rw [Finset.univ_inter]
    exact hnonempty S (Finset.mem_union_right F hS)
  have hSUne : SU.Nonempty := by
    refine ⟨(Finset.univ : Finset V).card, Finset.univ, ?_, rfl⟩
    intro S hS
    rw [Finset.univ_inter]
    exact hnonempty S hS
  have hlower : sInf SF + sInf SG ≤ sInf SU := by
    obtain ⟨T, hT, hTcard⟩ := Nat.sInf_mem hSUne
    have hTFmem : (T ∩ U).card ∈ SF :=
      ⟨T ∩ U, restrict F T U hFU (fun S hS => hT S (Finset.mem_union_left G hS)), rfl⟩
    have hTGmem : (T ∩ W).card ∈ SG :=
      ⟨T ∩ W, restrict G T W hGW (fun S hS => hT S (Finset.mem_union_right F hS)), rfl⟩
    have h1 : sInf SF ≤ (T ∩ U).card := Nat.sInf_le hTFmem
    have h2 : sInf SG ≤ (T ∩ W).card := Nat.sInf_le hTGmem
    have hdisj : Disjoint (T ∩ U) (T ∩ W) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUW
    have hsub : (T ∩ U) ∪ (T ∩ W) ⊆ T :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hle : ((T ∩ U) ∪ (T ∩ W)).card ≤ T.card := Finset.card_le_card hsub
    calc sInf SF + sInf SG ≤ (T ∩ U).card + (T ∩ W).card := Nat.add_le_add h1 h2
      _ = ((T ∩ U) ∪ (T ∩ W)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ T.card := hle
      _ = sInf SU := hTcard
  have hupper : sInf SU ≤ sInf SF + sInf SG := by
    obtain ⟨TF, hTF, hTFcard⟩ := Nat.sInf_mem hFne
    obtain ⟨TG, hTG, hTGcard⟩ := Nat.sInf_mem hGne
    have hAF : ∀ S ∈ F, ((TF ∩ U) ∩ S).Nonempty := restrict F TF U hFU hTF
    have hAG : ∀ S ∈ G, ((TG ∩ W) ∩ S).Nonempty := restrict G TG W hGW hTG
    have hunion : ∀ S ∈ F ∪ G, (((TF ∩ U) ∪ (TG ∩ W)) ∩ S).Nonempty := by
      intro S hS
      rcases Finset.mem_union.mp hS with hSF' | hSG'
      · obtain ⟨x, hx⟩ := hAF S hSF'
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
      · obtain ⟨x, hx⟩ := hAG S hSG'
        exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2⟩⟩
    have hmem : ((TF ∩ U) ∪ (TG ∩ W)).card ∈ SU := ⟨_, hunion, rfl⟩
    have hle : sInf SU ≤ ((TF ∩ U) ∪ (TG ∩ W)).card := Nat.sInf_le hmem
    have hdisj : Disjoint (TF ∩ U) (TG ∩ W) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hUW
    have hcardeq : ((TF ∩ U) ∪ (TG ∩ W)).card = (TF ∩ U).card + (TG ∩ W).card :=
      Finset.card_union_of_disjoint hdisj
    have hle1 : (TF ∩ U).card ≤ TF.card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : (TG ∩ W).card ≤ TG.card := Finset.card_le_card Finset.inter_subset_left
    calc sInf SU ≤ ((TF ∩ U) ∪ (TG ∩ W)).card := hle
      _ = (TF ∩ U).card + (TG ∩ W).card := hcardeq
      _ ≤ TF.card + TG.card := Nat.add_le_add hle1 hle2
      _ = sInf SF + sInf SG := by rw [hTFcard, hTGcard]
  exact le_antisymm hupper hlower
