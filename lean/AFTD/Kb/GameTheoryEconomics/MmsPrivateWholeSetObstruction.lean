import AFTD.Prelude

/-!
# mms_private_whole_set_obstruction

Topic: fair_division   Node: d1ecef223d07

Provenance: helper lemma. Failure of a relaxation in the search for OP-4106 in IN-2718. Experiment 77254 and state/campaigns/subadditive_half_mms/session8.md. This is not an allocation counterexample.

Two copies of four vertices have the same array of eight positions, each linked to a single vertex index. For each distinguished position a and vertex index x there is an increasing intersecting family of sets of positions, containing the singleton of a exactly when a links to x. However one selects a and disjoint sets of positions on the two sides with a on one side, on some side a vertex is in trouble because the selected set belongs to its family, and no position other than a on the opposite side links to it. These conditions alone cannot justify assigning entire shared sets to one color.
-/

theorem mms_private_whole_set_obstruction :
    ∃ (F : Fin 8 → Option (Fin 3))
      (B : Fin 8 → Option (Fin 3) → Set (Fin 8) → Prop),
      (∀ a x S T, S ⊆ T → B a x S → B a x T) ∧
      (∀ a x S T, B a x S → B a x T → ∃ e, e ∈ S ∧ e ∈ T) ∧
      (∀ a x, B a x {a} ↔ x = F a) ∧
      ∀ (a : Fin 8) (S : Bool → Set (Fin 8)), Disjoint (S false) (S true) →
        (∃ d, a ∈ S d) →
        ∃ d x, B a x (S d) ∧ ¬ ∃ e ∈ S (!d), e ≠ a ∧ F e = x := by
  let g := fun e : Fin 8 => (⟨e.val / 3, by omega⟩ : Fin 3)
  let f := fun a e : Fin 8 => (⟨(e.val % 3 + 3 - a.val % 3 + (g a).val) % 3, by omega⟩ : Fin 3)
  have self : ∀ a, f a a = g a := by decide
  have inj : ∀ a e h, g e = g a → g h = g a → f a e = f a h → e = h := by
    intro a e h p q t
    simp only [f,g,Fin.mk.injEq] at p q t
    omega
  let B (a : Fin 8) (x : Option (Fin 3)) (S : Set (Fin 8)) :=
    match x with
    | none => a ∈ S ∧ ∃ e ∈ S, g e ≠ g a
    | some i => ∃ e ∈ S, g e = g a ∧ f a e = i
  refine ⟨fun e => some (g e),B,?_,?_,?_,?_⟩
  · rintro a (_|i) S T h
    · rintro ⟨p,e,q,r⟩
      exact ⟨h p,e,h q,r⟩
    rintro ⟨e,p,r,s⟩
    exact ⟨e,h p,r,s⟩
  · rintro a (_|i) S T
    · exact fun p q => ⟨a,p.1,q.1⟩
    rintro ⟨e,p,v,u⟩ ⟨h,q,w,l⟩
    exact ⟨e,p,(inj a e h v w (u.trans l.symm)).symm ▸ q⟩
  · rintro a (_|i) <;> simp [B,self,eq_comm]
  intro a S _ m
  obtain ⟨d,r⟩ := m
  by_contra! h
  obtain ⟨e,p,n,q⟩ := h d (some (g a)) ⟨a,r,rfl,self a⟩
  have v : g e = g a := Option.some.inj q
  obtain ⟨b,u,_,w⟩ := h (!d) (some (f a e)) ⟨e,p,v,rfl⟩
  rw [Bool.not_not] at u
  have t : g b ≠ g a := fun z =>
    n (inj a e a v rfl (((Option.some.inj w).symm.trans z).trans (self a).symm))
  obtain ⟨j,_,_,s⟩ := h d none ⟨r,b,u,t⟩
  cases s
