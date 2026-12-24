import AFTD.Prelude

/-!
# mms_pin_core

Topic: fair_division   Node: 143ef14387d0

Provenance: helper lemma. Finite counting step for the private extension bound, OP-4106 IN-2718. See state/campaigns/subadditive_half_mms/session8.md. The sets of size two record the two classes meeting a shared good.

In a nonempty finite list of two-element sets, with at least as many entries as possible points, there is a nonempty sublist with as many entries as covered points. Every nonempty proper sublist covers more points than its length, and each covered point occurs twice in the chosen sublist.
-/

theorem mms_pin_core {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
    (F : β → Finset ι) (h : ∀ e, (F e).card = 2)
    (pos : 0 < Fintype.card β) (size : Fintype.card ι ≤ Fintype.card β) :
    ∃ L : Finset β, L.Nonempty ∧ (L.biUnion F).card = L.card ∧
      (∀ K : Finset β, K ⊂ L → K.Nonempty → K.card < (K.biUnion F).card) ∧
      ∀ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card = 2 := by
  have huniv_ne : (Finset.univ : Finset β).Nonempty := by
    rw [Finset.univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp pos
  have huniv_le : ((Finset.univ : Finset β).biUnion F).card ≤ (Finset.univ : Finset β).card := by
    have : ((Finset.univ : Finset β).biUnion F).card ≤ Fintype.card ι := Finset.card_le_univ _
    rw [Finset.card_univ]
    omega
  let S := (Finset.univ : Finset (Finset β)).filter (fun L => L.Nonempty ∧ (L.biUnion F).card ≤ L.card)
  have hS : S.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, huniv_ne, huniv_le⟩
  obtain ⟨L, hL, hLmin⟩ := Finset.exists_min_image S Finset.card hS
  rw [Finset.mem_filter] at hL
  have hLne : L.Nonempty := hL.2.1
  have hLle : (L.biUnion F).card ≤ L.card := hL.2.2
  have hLmin' : ∀ K : Finset β, K.Nonempty → (K.biUnion F).card ≤ K.card → L.card ≤ K.card := by
    intro K hKne hKle
    have hK : K ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hKne, hKle⟩
    exact hLmin K hK
  have hL2 : 2 ≤ L.card := by
    by_contra! hlt
    have h1 : L.card = 1 := by
      have := Finset.card_pos.mpr hLne
      omega
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.singleton_biUnion, Finset.card_singleton] at hLle
    have he := h e
    omega
  have hprop3 : ∀ K : Finset β, K ⊂ L → K.Nonempty → K.card < (K.biUnion F).card := by
    intro K hKss hKne
    by_contra! hle
    have := hLmin' K hKne hle
    have := Finset.card_lt_card hKss
    omega
  have hLcard : (L.biUnion F).card = L.card := by
    obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < L.card)
    let K := L.erase e
    have hKss : K ⊂ L := Finset.erase_ssubset he
    have hKne : K.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hKempty
      have : K.card = 0 := Finset.card_eq_zero.mpr hKempty
      rw [Finset.card_erase_of_mem he] at this
      omega
    have hKprop := hprop3 K hKss hKne
    have hKsub : K.biUnion F ⊆ L.biUnion F := Finset.biUnion_subset_biUnion_of_subset_left F (Finset.erase_subset e L)
    have hKcard_le : (K.biUnion F).card ≤ (L.biUnion F).card := Finset.card_le_card hKsub
    have hKcard : K.card = L.card - 1 := Finset.card_erase_of_mem he
    omega
  have hprop4_ge : ∀ x ∈ L.biUnion F, 2 ≤ (L.filter fun e => x ∈ F e).card := by
    intro x hx
    have hpos : 0 < (L.filter fun e => x ∈ F e).card := by
      rw [Finset.mem_biUnion] at hx
      obtain ⟨e, heL, hxe⟩ := hx
      rw [Finset.card_pos]
      refine ⟨e, ?_⟩
      simp [heL, hxe]
    by_contra! hlt
    have hone : (L.filter fun e => x ∈ F e).card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.mp hone
    have heL : e ∈ L := by
      have : e ∈ L.filter fun e => x ∈ F e := by rw [he]; exact Finset.mem_singleton_self e
      simp at this
      exact this.1
    let K := L.erase e
    have hKss : K ⊂ L := Finset.erase_ssubset heL
    have hKne : K.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hKempty
      have : K.card = 0 := Finset.card_eq_zero.mpr hKempty
      rw [Finset.card_erase_of_mem heL] at this
      omega
    have hxK : x ∉ K.biUnion F := by
      rw [Finset.mem_biUnion]
      rintro ⟨e', he'K, hxe'⟩
      rw [Finset.mem_erase] at he'K
      have he'filt : e' ∈ L.filter fun e => x ∈ F e := by
        simp [he'K.2, hxe']
      rw [he, Finset.mem_singleton] at he'filt
      exact he'K.1 he'filt
    have hsub : K.biUnion F ⊆ (L.biUnion F).erase x := by
      intro y hy
      rw [Finset.mem_erase]
      have hyL : y ∈ L.biUnion F := by
        obtain ⟨e', he'K, hye'⟩ := Finset.mem_biUnion.mp hy
        exact Finset.mem_biUnion.mpr ⟨e', Finset.erase_subset e L he'K, hye'⟩
      refine ⟨?_, hyL⟩
      rintro rfl
      exact hxK hy
    have hcard1 : (K.biUnion F).card ≤ (L.biUnion F).card - 1 := by
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx] at this
      exact this
    have hprop := hprop3 K hKss hKne
    have hKcard : K.card = L.card - 1 := Finset.card_erase_of_mem heL
    omega
  have hsum_eq : (∑ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card) = 2 * L.card := by
    have h1 : (∑ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card) =
        ∑ x ∈ L.biUnion F, ∑ e ∈ L, (if x ∈ F e then 1 else 0 : ℕ) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (@Finset.sum_boole β ℕ _ (fun e => x ∈ F e) _ L).symm
    rw [h1, Finset.sum_comm]
    have h2 : ∀ e ∈ L, (∑ x ∈ L.biUnion F, (if x ∈ F e then 1 else 0 : ℕ)) = 2 := by
      intro e he
      have : (∑ x ∈ L.biUnion F, (if x ∈ F e then 1 else 0 : ℕ)) =
          ((L.biUnion F).filter fun x => x ∈ F e).card :=
        @Finset.sum_boole ι ℕ _ (fun x => x ∈ F e) _ (L.biUnion F)
      rw [this]
      have hsub : F e ⊆ L.biUnion F := Finset.subset_biUnion_of_mem F he
      have heq : (L.biUnion F).filter (fun x => x ∈ F e) = F e := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · intro hx; exact hx.2
        · intro hx; exact ⟨hsub hx, hx⟩
      rw [heq, h e]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Nat.nsmul_eq_mul, mul_comm]
  have hprop4 : ∀ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card = 2 := by
    intro y hy
    have h1 : ∑ x ∈ L.biUnion F, (L.filter fun e => x ∈ F e).card =
        (L.filter fun e => y ∈ F e).card + ∑ x ∈ (L.biUnion F).erase y, (L.filter fun e => x ∈ F e).card :=
      (Finset.add_sum_erase (L.biUnion F) (fun x => (L.filter fun e => x ∈ F e).card) hy).symm
    have h2 : ∑ x ∈ (L.biUnion F).erase y, (2 : ℕ) ≤
        ∑ x ∈ (L.biUnion F).erase y, (L.filter fun e => x ∈ F e).card := by
      apply Finset.sum_le_sum
      intro x hx
      exact hprop4_ge x (Finset.mem_of_mem_erase hx)
    rw [Finset.sum_const, Nat.nsmul_eq_mul] at h2
    have h3 : ((L.biUnion F).erase y).card + 1 = (L.biUnion F).card := Finset.card_erase_add_one hy
    have hy_ge := hprop4_ge y hy
    omega
  refine ⟨L, hLne, hLcard, hprop3, hprop4⟩
