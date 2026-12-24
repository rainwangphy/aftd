import AFTD.Prelude

/-!
# mms_pin_fill

Topic: fair_division   Node: 1d97b8b9d455

Provenance: helper lemma. Finite counting step for the private extension bound, OP-4106 IN-2718. See state/campaigns/subadditive_half_mms/session8.md. The sets of size two record the two classes meeting a shared good.

For a family indexed by L with as many sets as covered points and every proper nonempty subfamily covering more points than its length, omit sets a and e. Set e has two points. Remove two points R from set e, or one if a and e coincide. Every remaining point can be assigned to a distinct remaining set containing it.
-/

open Finset

theorem mms_pin_fill {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (F : β → Finset ι) (L : Finset β)
    (size : (L.biUnion F).card = L.card)
    (small : ∀ K : Finset β, K ⊂ L → K.Nonempty → K.card < (K.biUnion F).card)
    (a e : β) (ha : a ∈ L) (he : e ∈ L)
    (pair : (F e).card = 2) (R : Finset ι) (sub : R ⊆ F e) (num : R.card = if e = a then 1 else 2) :
    ∃ f : ι → β, Set.InjOn f (↑(L.biUnion F \ R)) ∧
      ∀ x ∈ L.biUnion F \ R, f x ∈ L ∧ f x ≠ a ∧ f x ≠ e ∧ x ∈ F (f x) := by
  classical
  let U := (L.erase a).erase e
  let V := L.biUnion F \ R
  have r : R ⊆ L.biUnion F := fun _ q => mem_biUnion.mpr ⟨e,he,sub q⟩
  have same : V.card = U.card := by
    unfold V U
    rw [card_sdiff_of_subset r,size,num]
    by_cases n : e = a
    · simp [n,card_erase_of_mem ha]
    rw [if_neg n,card_erase_of_mem (mem_erase.mpr ⟨n,he⟩),card_erase_of_mem ha]
    omega
  let G := fun y : U => F y.val \ R
  have cond (K : Finset U) : K.card ≤ (K.biUnion G).card := by
    let T := K.image Subtype.val
    have c : T.card = K.card := card_image_of_injective _ Subtype.val_injective
    have t : T ⊆ U := by
      intro x p
      obtain ⟨y,_,rfl⟩ := mem_image.mp p
      exact y.property
    have b : T ⊆ L.erase a := t.trans (erase_subset _ _)
    have z : (T.biUnion F) \ R = K.biUnion G := by
      ext x
      simp only [T,G,mem_sdiff,mem_biUnion,mem_image]
      aesop
    rw [← c,← z]
    by_cases u : T.Nonempty
    · by_cases n : e = a
      · have m := small T ((ssubset_iff_of_subset (b.trans (erase_subset _ _))).mpr
          ⟨a,ha,fun g => (mem_erase.mp (b g)).1 rfl⟩) u
        have i : (T.biUnion F).card ≤ (T.biUnion F \ R).card + R.card :=
          card_le_card_sdiff_add_card
        rw [if_pos n] at num
        omega
      have j : e ∉ T := fun g => (mem_erase.mp (t g)).1 rfl
      have d := insert_subset (mem_erase.mpr ⟨n,he⟩) b
      have m := small (insert e T) ((ssubset_iff_of_subset (d.trans (erase_subset _ _))).mpr
        ⟨a,ha,fun g => (mem_erase.mp (d g)).1 rfl⟩) (insert_nonempty _ _)
      rw [card_insert_of_notMem j,biUnion_insert] at m
      have i := card_union_le (F e) (T.biUnion F \ R)
      have k : F e ∪ T.biUnion F ⊆ F e ∪ (T.biUnion F \ R) := by
        intro x q
        by_cases g : x ∈ R
        · exact mem_union_left _ (sub g)
        exact mem_union.mpr ((mem_union.mp q).imp_right (fun p => mem_sdiff.mpr ⟨p,g⟩))
      have o := card_le_card k
      omega
    simp [not_nonempty_iff_eq_empty.mp u]
  obtain ⟨g,hg,v⟩ := (all_card_le_biUnion_card_iff_exists_injective G).mp cond
  have all : univ.image g = V := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro x m
      obtain ⟨y,_,rfl⟩ := mem_image.mp m
      obtain ⟨k,b⟩ := mem_sdiff.mp (v y)
      exact mem_sdiff.mpr ⟨mem_biUnion.mpr
        ⟨y.val,(mem_erase.mp (mem_erase.mp y.property).2).2,k⟩,b⟩
    rw [card_image_of_injective _ hg,card_univ,Fintype.card_coe,same]
  have surj (x) (w : x ∈ V) : ∃ y, g y = x := by
    rw [← all] at w
    simpa using w
  choose y hy using surj
  refine ⟨fun x => if h : x ∈ V then (y x h).val else a,?_,?_⟩
  · intro x p z q eq
    change x ∈ V at p
    change z ∈ V at q
    dsimp only at eq
    rw [dif_pos p,dif_pos q] at eq
    exact (hy x p).symm.trans ((congrArg g (Subtype.ext eq)).trans (hy z q))
  intro x p
  dsimp only
  rw [dif_pos p]
  obtain ⟨n,z⟩ := mem_erase.mp (y x p).property
  obtain ⟨m,b⟩ := mem_erase.mp z
  have d := (mem_sdiff.mp (v (y x p))).1
  rw [hy x p] at d
  exact ⟨b,m,n,d⟩
