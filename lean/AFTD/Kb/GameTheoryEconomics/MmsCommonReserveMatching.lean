import AFTD.Prelude

/-!
# mms_common_reserve_matching

Topic: fair_division   Node: f37db5f2e8bd

Provenance: helper lemma. Finite matching step for OP-4106, IN-2732. Joint deletion of players inactive for a subfamily of choices. See state/campaigns/subadditive_half_mms/session9.md.

Let L index finite sets F contained in a finite set V of cardinality at most that of L. Suppose every nonempty subfamily covering no more points than its size covers V. Choose any point r of V and index a of L. Then every point of V except r can be assigned to a distinct index in L other than a whose set contains the point.
-/

theorem mms_common_reserve_matching {ι β : Type} [DecidableEq ι] [DecidableEq β]
    (V : Finset ι) (L : Finset β) (F : β → Finset ι)
    (card : V.card ≤ L.card) (sub : ∀ e ∈ L, F e ⊆ V)
    (rich : ∀ J ⊆ L, J.Nonempty → (J.biUnion F).card ≤ J.card → V ⊆ J.biUnion F)
    (a : β) (ha : a ∈ L) (r : ι) (hr : r ∈ V) :
    ∃ f : ι → β, Set.InjOn f (↑(V.erase r)) ∧
      ∀ x ∈ V.erase r, f x ∈ L ∧ f x ≠ a ∧ x ∈ F (f x) := by
  classical
  let M := V.erase r
  let G (x : M) := (L.erase a).filter (fun e => x.val ∈ F e)
  have cond (K : Finset M) : K.card ≤ (K.biUnion G).card := by
    by_contra! bad
    let X := K.image Subtype.val
    have eq : X.card = K.card := Finset.card_image_of_injective _ Subtype.val_injective
    have xv : X ⊆ V := by
      intro x h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp z.property).2
    have less : X.card < V.card := by
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset xv).mpr ⟨r,hr,?_⟩
      intro q
      obtain ⟨z,_,h⟩ := Finset.mem_image.mp q
      exact (Finset.mem_erase.mp z.property).1 h
    let J := L.erase a \ K.biUnion G
    have incl : J ⊆ L := Finset.sdiff_subset.trans (Finset.erase_subset _ _)
    have dis : J.biUnion F ⊆ V \ X := by
      intro y q
      obtain ⟨e,m,h⟩ := Finset.mem_biUnion.mp q
      refine Finset.mem_sdiff.mpr ⟨sub e (incl m) h,?_⟩
      intro t
      obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp t
      exact (Finset.mem_sdiff.mp m).2
        (Finset.mem_biUnion.mpr ⟨x,p,Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp m).1,h⟩⟩)
    have t : K.biUnion G ⊆ L.erase a := by
      intro e p
      obtain ⟨x,_,h⟩ := Finset.mem_biUnion.mp p
      exact (Finset.mem_filter.mp h).1
    have len : J.card = L.card - 1 - (K.biUnion G).card := by
      unfold J; rw [Finset.card_sdiff_of_subset t,Finset.card_erase_of_mem ha]
    have u := Finset.card_le_card dis
    rw [Finset.card_sdiff_of_subset xv] at u
    have z := Finset.card_le_card (rich J incl (Finset.card_pos.mp (by omega)) (by omega))
    omega
  obtain ⟨h,inj,v⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective G).mp cond
  refine ⟨fun x => if m : x ∈ M then h ⟨x,m⟩ else a,?_,?_⟩
  · intro x hx y hy e
    change x ∈ M at hx
    change y ∈ M at hy
    simp only [dif_pos hx,dif_pos hy] at e
    exact congrArg Subtype.val (inj e)
  intro x hx
  change x ∈ M at hx
  simp only [dif_pos hx]
  obtain ⟨p,q⟩ := Finset.mem_filter.mp (v ⟨x,hx⟩)
  exact ⟨(Finset.mem_erase.mp p).2,(Finset.mem_erase.mp p).1,q⟩
