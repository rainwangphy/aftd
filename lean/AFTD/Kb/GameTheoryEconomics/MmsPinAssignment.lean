import AFTD.Prelude

/-!
# mms_pin_assignment

Topic: fair_division   Node: f8b04fec98a1

Provenance: helper lemma. Routine finite reduction for OP-4106, IN-2718. See state/campaigns/subadditive_half_mms/session8.md, Removing outside contacts.

Given at least as many nonempty finite sets as there are ground points, with at least one set, choose a distinguished set a and a closed group consisting of a point r and some other points M. This group contains the set a. Every point of M can be matched to a different set other than a containing it and contained in the group.
-/

theorem mms_pin_assignment {ι β : Type} [DecidableEq ι] [DecidableEq β]
    [Fintype ι] [Fintype β] (F : β → Finset ι) (h : ∀ e, (F e).Nonempty)
    (pos : 0 < Fintype.card β) (size : Fintype.card ι ≤ Fintype.card β) :
    ∃ (a : β) (r : ι) (M : Finset ι) (f : ι → β), r ∉ M ∧ F a ⊆ insert r M ∧
      Set.InjOn f (↑M) ∧
      ∀ x ∈ M, f x ≠ a ∧ x ∈ F (f x) ∧ F (f x) ⊆ insert r M := open Finset in by
  classical
  have huniv_ne : (univ : Finset β).Nonempty := by
    rw [univ_nonempty_iff]
    exact Fintype.card_pos_iff.mp pos
  have huniv_le : ((univ : Finset β).biUnion F).card ≤ (univ : Finset β).card := by
    have : ((univ : Finset β).biUnion F).card ≤ Fintype.card ι := card_le_univ _
    rw [card_univ]
    omega
  let S := (univ : Finset (Finset β)).filter (fun L => L.Nonempty ∧ (L.biUnion F).card ≤ L.card)
  have hS : S.Nonempty := by
    refine ⟨univ, ?_⟩
    rw [mem_filter]
    exact ⟨mem_univ _, huniv_ne, huniv_le⟩
  obtain ⟨L, hL, hLmin⟩ := exists_min_image S card hS
  rw [mem_filter] at hL
  have hLne : L.Nonempty := hL.2.1
  have hLle : (L.biUnion F).card ≤ L.card := hL.2.2
  have hLmin' : ∀ K : Finset β, K.Nonempty → (K.biUnion F).card ≤ K.card → L.card ≤ K.card := by
    intro K hKne hKle
    have hK : K ∈ S := by
      rw [mem_filter]
      exact ⟨mem_univ _, hKne, hKle⟩
    exact hLmin K hK
  have hprop3 : ∀ K : Finset β, K ⊂ L → K.Nonempty → K.card < (K.biUnion F).card := by
    intro K hKss hKne
    by_contra! hle
    have := hLmin' K hKne hle
    have := card_lt_card hKss
    omega
  have hLcard : (L.biUnion F).card = L.card := by
    by_cases h1 : L.card = 1
    · obtain ⟨e, rfl⟩ := card_eq_one.mp h1
      rw [singleton_biUnion, card_singleton] at hLle ⊢
      have he := (h e).card_pos
      omega
    · have hLgt1 : 1 < L.card := by
        have := card_pos.mpr hLne
        omega
      obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < L.card)
      let K := L.erase e
      have hKss : K ⊂ L := erase_ssubset he
      have hKne : K.Nonempty := by
        rw [nonempty_iff_ne_empty]
        intro hKempty
        have : K.card = 0 := card_eq_zero.mpr hKempty
        rw [card_erase_of_mem he] at this
        omega
      have hKprop := hprop3 K hKss hKne
      have hKsub : K.biUnion F ⊆ L.biUnion F := biUnion_subset_biUnion_of_subset_left F (erase_subset e L)
      have hKcard_le : (K.biUnion F).card ≤ (L.biUnion F).card := card_le_card hKsub
      have hKcard : K.card = L.card - 1 := card_erase_of_mem he
      omega
  obtain ⟨a, ha⟩ := hLne
  obtain ⟨r, hr⟩ := h a
  have hrL : r ∈ L.biUnion F := mem_biUnion.mpr ⟨a, ha, hr⟩
  let M := (L.biUnion F).erase r
  have hrM : r ∉ M := notMem_erase r (L.biUnion F)
  have hinsert : insert r M = L.biUnion F := insert_erase hrL
  have hFa : F a ⊆ insert r M := by
    rw [hinsert]
    exact subset_biUnion_of_mem F ha
  let U := L.erase a
  let G := fun u : U => (F u.val).erase r
  have cond (K : Finset U) : K.card ≤ (K.biUnion G).card := by
    let T := K.image Subtype.val
    have c : T.card = K.card := card_image_of_injective _ Subtype.val_injective
    have t : T ⊆ U := by
      intro x p
      obtain ⟨y, _, rfl⟩ := mem_image.mp p
      exact y.property
    have b : T ⊆ L.erase a := t
    have z : (T.biUnion F).erase r = K.biUnion G := by
      ext x
      simp only [G, T, mem_biUnion, mem_erase, mem_image]
      aesop
    rw [← c, ← z]
    by_cases u : T.Nonempty
    · have m := hprop3 T ((ssubset_iff_of_subset (b.trans (erase_subset _ _))).mpr
        ⟨a, ha, fun g => (mem_erase.mp (b g)).1 rfl⟩) u
      have hpred := pred_card_le_card_erase (s := T.biUnion F) (a := r)
      omega
    · simp [not_nonempty_iff_eq_empty.mp u]
  obtain ⟨g, hg, v⟩ := (all_card_le_biUnion_card_iff_exists_injective G).mp cond
  have all : univ.image g = M := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x mx
      obtain ⟨u, _, rfl⟩ := mem_image.mp mx
      have gu : g u ∈ G u := v u
      simp only [G, mem_erase] at gu
      simp only [M, mem_erase, mem_biUnion]
      exact ⟨gu.1, ⟨u.val, (mem_erase.mp u.property).2, gu.2⟩⟩
    · have same : M.card = U.card := by
        dsimp [M, U]
        rw [card_erase_of_mem hrL, card_erase_of_mem ha, hLcard]
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe, same]
  have surj (x) (w : x ∈ M) : ∃ y, g y = x := by
    rw [← all] at w
    simpa using w
  choose y hy using surj
  let f : ι → β := fun x => if h : x ∈ M then (y x h).val else a
  refine ⟨a, r, M, f, hrM, hFa, ?_, ?_⟩
  · intro x p z q eq
    change x ∈ M at p
    change z ∈ M at q
    dsimp only [f] at eq
    rw [dif_pos p, dif_pos q] at eq
    exact (hy x p).symm.trans ((congrArg g (Subtype.ext eq)).trans (hy z q))
  · intro x p
    dsimp only [f]
    rw [dif_pos p]
    obtain ⟨hne, hmemL⟩ := mem_erase.mp (y x p).property
    have gu := v (y x p)
    rw [hy x p] at gu
    have hx : x ∈ F (y x p).val := (mem_erase.mp gu).2
    have hsub : F (y x p).val ⊆ insert r M := by
      rw [hinsert]
      exact subset_biUnion_of_mem F hmemL
    exact ⟨hne, hx, hsub⟩
