import AFTD.Prelude

/-!
# mms_pin_peel

Topic: fair_division   Node: 48b43bc14dd5

Provenance: helper lemma. Routine finite reduction for OP-4106, IN-2718. See state/campaigns/subadditive_half_mms/session8.md, Removing outside contacts.

Given finite classes with arbitrary activity predicates inactive at the empty set, and a region G, remove some vertices. Each removed vertex keeps an inactive subset of its contact with G. After deleting all kept subsets from G, the removed vertices have empty contact with what remains and the surviving vertices have active contact with it.
-/

theorem mms_pin_peel {ι α : Type} [DecidableEq ι] [DecidableEq α] [Fintype ι]
    (C : ι → Finset α) (G : Finset α) (A : ι → Finset α → Prop)
    (h : ∀ x, ¬ A x ∅) :
    ∃ (S : Finset ι) (R : ι → Finset α),
      (∀ x, R x ⊆ C x ∩ G ∧ ¬ A x (R x)) ∧ (∀ x ∈ S, R x = ∅) ∧
      (∀ x ∉ S, Disjoint (C x) (G \ Finset.univ.biUnion R)) ∧
      ∀ x ∈ S, A x (C x ∩ (G \ Finset.univ.biUnion R)) := by
  classical
  let Q : Finset ι → Prop := fun S =>
    ∃ R : ι → Finset α,
      (∀ x, R x ⊆ C x ∩ G ∧ ¬ A x (R x)) ∧
      (∀ x ∈ S, R x = ∅) ∧
      (∀ x ∉ S, Disjoint (C x) (G \ Finset.univ.biUnion R))
  let valid : Finset (Finset ι) := Finset.univ.powerset.filter Q
  have hvalid : valid.Nonempty := by
    refine ⟨Finset.univ, ?_⟩
    dsimp [valid]
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.subset_univ _, ?_⟩
    refine ⟨fun _ => ∅, ?_, ?_, ?_⟩
    · intro x
      exact ⟨Finset.empty_subset _, h x⟩
    · intro x hx
      rfl
    · intro x hx
      exact absurd (Finset.mem_univ x) hx
  obtain ⟨S0, hS0valid, hmin⟩ :=
    Finset.exists_min_image valid Finset.card hvalid
  have hS0Q : Q S0 := (Finset.mem_filter.mp hS0valid).2
  rcases hS0Q with ⟨R, hRsub, hRzero, hRdisj⟩
  refine ⟨S0, R, hRsub, hRzero, hRdisj, ?_⟩
  intro x hx
  by_contra hxA
  let T : Finset α := C x ∩ (G \ Finset.univ.biUnion R)
  let S1 : Finset ι := S0.erase x
  let R1 : ι → Finset α := Function.update R x T
  have hRx : R x = ∅ := hRzero x hx
  have hVmono : Finset.univ.biUnion R ⊆ Finset.univ.biUnion R1 := by
    refine Finset.biUnion_mono ?_
    intro y hy
    by_cases hyx : y = x
    · subst y
      rw [hRx]
      exact Finset.empty_subset _
    · have hR1y : R1 y = R y := Function.update_of_ne hyx T R
      rw [hR1y]
  have hTsubV1 : T ⊆ Finset.univ.biUnion R1 := by
    have := Finset.subset_biUnion_of_mem R1 (Finset.mem_univ x)
    simpa [R1] using this
  have hQ1 : Q S1 := by
    refine ⟨R1, ?_, ?_, ?_⟩
    · intro y
      by_cases hyx : y = x
      · subst y
        constructor
        · intro a ha
          have haT : a ∈ T := by simpa [R1] using ha
          have ha' := Finset.mem_inter.mp haT
          have haG := (Finset.mem_sdiff.mp ha'.2).1
          exact Finset.mem_inter.mpr ⟨ha'.1, haG⟩
        · simpa [R1] using hxA
      · have hR1y : R1 y = R y := Function.update_of_ne hyx T R
        simpa [hR1y] using hRsub y
    · intro y hyS1
      have hyS0 : y ∈ S0 := (Finset.mem_erase.mp hyS1).2
      have hyx : y ≠ x := (Finset.mem_erase.mp hyS1).1
      have hR1y : R1 y = R y := Function.update_of_ne hyx T R
      rw [hR1y]
      exact hRzero y hyS0
    · intro y hyS1
      by_cases hyx : y = x
      · subst y
        rw [Finset.disjoint_left]
        intro a haC haRem
        have haG : a ∈ G := (Finset.mem_sdiff.mp haRem).1
        have haNotV1 : a ∉ Finset.univ.biUnion R1 := (Finset.mem_sdiff.mp haRem).2
        have haNotV : a ∉ Finset.univ.biUnion R := fun hv => haNotV1 (hVmono hv)
        have haT : a ∈ T :=
          Finset.mem_inter.mpr ⟨haC, Finset.mem_sdiff.mpr ⟨haG, haNotV⟩⟩
        exact haNotV1 (hTsubV1 haT)
      · have hyS0 : y ∉ S0 := by
          intro hy
          apply hyS1
          exact Finset.mem_erase.mpr ⟨hyx, hy⟩
        refine Finset.disjoint_of_subset_right ?_ (hRdisj y hyS0)
        exact Finset.sdiff_subset_sdiff (subset_refl G) hVmono
  have hS1valid : S1 ∈ valid := by
    dsimp [valid]
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.subset_univ _, hQ1⟩
  have hle : S0.card ≤ S1.card := hmin S1 hS1valid
  have hlt : S1.card < S0.card := Finset.card_erase_lt_of_mem hx
  omega
