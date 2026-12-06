import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.C

/-!
# matroid_hidden_balanced_intermediate_incidence_witness

Topic: algorithms   Node: 5de6675fde84

Provenance: helper lemma. Balanced counterexample to the low-or-high incidence dichotomy for the OP-1998 hidden-class route.

For every m≥2 there are k=m³ colors and k bins, each with d=m² rows, such that every color has d rows, the total number of nonempty color-bin cells is km, and no cell is a singleton. Thus these balanced instances have unbounded incidences per color but a vanishing incidence-to-row ratio, defeating any fixed-C low-incidence versus positive-fraction high-incidence dichotomy for the given partition.
-/

private lemma matroid_hidden_balanced_intermediate_incidence_witness_card_filter_equiv
    {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ≃ β) (p : β → γ) (a : γ) :
    (Finset.univ.filter fun x => p (e x) = a).card =
      (Finset.univ.filter fun y => p y = a).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx
  · intro x1 hx1 x2 hx2 h
    exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    simpa using hy

private lemma matroid_hidden_balanced_intermediate_incidence_witness_g0_card
    (m : ℕ) (ec : (Fin (m^2) × Fin m) ≃ Fin (m^3)) :
    ∀ a : Fin (m^3),
      (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        ec x.1 = a).card = m^2 := by
  intro a
  let p : Fin (m^2) × Fin m := ec.symm a
  have hiff : ∀ x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)),
      ec x.1 = a ↔ x.1 = p := by
    intro x
    exact (Equiv.eq_symm_apply ec).symm
  rw [show (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        ec x.1 = a)
      = (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
          x.1 = p) from by
    apply Finset.filter_congr
    intro x _
    exact hiff x]
  calc
    (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        x.1 = p).card
        = (Finset.univ : Finset (Fin m × Fin m)).card := by
          refine Finset.card_bij
            (fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) => fun _ => x.2) ?_ ?_ ?_
          · intro x hx
            simp
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            ext <;> simp [hx₁, hx₂, h]
          · intro y hy
            refine ⟨(p, y), ?_, rfl⟩
            simp
    _ = m^2 := by simp [Fintype.card_prod]; ring

private lemma matroid_hidden_balanced_intermediate_incidence_witness_f0_card
    (m : ℕ) (ec : (Fin (m^2) × Fin m) ≃ Fin (m^3)) :
    ∀ a : Fin (m^3),
      (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        ec (x.1.1, x.2.1) = a).card = m^2 := by
  intro a
  let p : Fin (m^2) × Fin m := ec.symm a
  have hiff : ∀ x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)),
      ec (x.1.1, x.2.1) = a ↔ (x.1.1, x.2.1) = p := by
    intro x
    exact (Equiv.eq_symm_apply ec).symm
  rw [show (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        ec (x.1.1, x.2.1) = a)
      = (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
          (x.1.1, x.2.1) = p) from by
    apply Finset.filter_congr
    intro x _
    exact hiff x]
  obtain ⟨j, t⟩ := p
  have hfilter_eq : (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        (x.1.1, x.2.1) = (j, t))
      = (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
          x.1.1 = j ∧ x.2.1 = t) := by
    apply Finset.filter_congr
    intro x _
    simp
  rw [hfilter_eq]
  calc
    (Finset.univ.filter fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) =>
        x.1.1 = j ∧ x.2.1 = t).card
        = (Finset.univ : Finset (Fin m × Fin m)).card := by
          refine Finset.card_bij
            (fun x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) => fun _ => (x.1.2, x.2.2)) ?_ ?_ ?_
          · intro x hx
            simp
          · intro x₁ hx₁ x₂ hx₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
            rcases x₁ with ⟨⟨j₁, s₁⟩, ⟨t₁, c₁⟩⟩
            rcases x₂ with ⟨⟨j₂, s₂⟩, ⟨t₂, c₂⟩⟩
            simp only [Prod.mk.injEq] at hx₁ hx₂ h ⊢
            exact ⟨⟨hx₁.1.trans hx₂.1.symm, h.1⟩, ⟨hx₁.2.trans hx₂.2.symm, h.2⟩⟩
          · intro y hy
            refine ⟨((j, y.1), (t, y.2)), ?_, rfl⟩
            simp
    _ = m^2 := by simp [Fintype.card_prod]; ring

private lemma matroid_hidden_balanced_intermediate_incidence_witness_cells_card
    (m : ℕ) (hm : 2 ≤ m) (ec : (Fin (m^2) × Fin m) ≃ Fin (m^3)) :
    (Finset.univ.filter fun z : Fin (m^3) × Fin (m^3) =>
        ∃ x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)),
          ec x.1 = z.1 ∧ ec (x.1.1, x.2.1) = z.2).card = (m^3)*m := by
  let c : Fin m := ⟨0, by omega⟩
  let cellFn : ((Fin (m^2) × Fin m) × Fin m) → Fin (m^3) × Fin (m^3) :=
    fun y => (ec y.1, ec (y.1.1, y.2))
  have hset : (Finset.univ.filter fun z : Fin (m^3) × Fin (m^3) =>
        ∃ x : ((Fin (m^2) × Fin m) × (Fin m × Fin m)),
          ec x.1 = z.1 ∧ ec (x.1.1, x.2.1) = z.2)
      = Finset.univ.image cellFn := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨x, h1, h2⟩
      refine ⟨(x.1, x.2.1), ?_⟩
      ext <;> simp [cellFn, h1, h2]
    · rintro ⟨y, hy⟩
      refine ⟨(y.1, (y.2, c)), ?_, ?_⟩
      · simpa [cellFn] using congrArg Prod.fst hy
      · simpa [cellFn] using congrArg Prod.snd hy
  have hcell_inj : Function.Injective cellFn := by
    intro y₁ y₂ hy
    rcases y₁ with ⟨⟨j₁, s₁⟩, t₁⟩
    rcases y₂ with ⟨⟨j₂, s₂⟩, t₂⟩
    simp only [cellFn, Prod.mk.injEq] at hy
    have h1 := ec.injective hy.1
    have h2 := ec.injective hy.2
    simp only [Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨hj, hs⟩
    rcases h2 with ⟨hj', ht⟩
    rw [hj, hs, ht]
  rw [hset, Finset.card_image_of_injective _ hcell_inj]
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

private lemma matroid_hidden_balanced_intermediate_incidence_witness_prod_repetition
    (m : ℕ) (hm : 2 ≤ m) (ec : (Fin (m^2) × Fin m) ≃ Fin (m^3)) :
    ∀ p : ((Fin (m^2) × Fin m) × (Fin m × Fin m)),
      ∃ q, q ≠ p ∧ ec q.1 = ec p.1 ∧
        ec (q.1.1, q.2.1) = ec (p.1.1, p.2.1) := by
  intro p
  rcases p with ⟨⟨j, s⟩, ⟨t, c⟩⟩
  haveI : Nontrivial (Fin m) := by
    haveI : NeZero m := ⟨by omega⟩
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
    intro h
    have := congrArg Fin.val h
    simp at this
  obtain ⟨c', hc'⟩ := exists_ne c
  refine ⟨((j, s), (t, c')), ?_, rfl, rfl⟩
  intro h
  apply hc'
  simpa using congrArg
    (fun p : ((Fin (m^2) × Fin m) × (Fin m × Fin m)) => p.2.2) h

theorem matroid_hidden_balanced_intermediate_incidence_witness
    (m : ℕ) (hm : 2 ≤ m) :
    ∃ (g f : Fin ((m^3)*(m^2)) → Fin (m^3)),
      (∀ a, (Finset.univ.filter fun x => g x=a).card=m^2) ∧
      (∀ b, (Finset.univ.filter fun x => f x=b).card=m^2) ∧
      (Finset.univ.filter fun z : Fin (m^3) × Fin (m^3) =>
        ∃ x, g x=z.1 ∧ f x=z.2).card=(m^3)*m ∧
      ∀ x, ∃ y, y ≠ x ∧ g y=g x ∧ f y=f x := by
  let Idx := ((Fin (m^2) × Fin m) × (Fin m × Fin m))
  let ec : (Fin (m^2) × Fin m) ≃ Fin (m^3) :=
    finProdFinEquiv.trans (finCongr (by ring : m^2 * m = m^3))
  let hcard : Fintype.card Idx = m^3 * m^2 := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : Fin (m^3 * m^2) ≃ Idx := (Fintype.equivFinOfCardEq hcard).symm
  let g0 : Idx → Fin (m^3) := fun x => ec x.1
  let f0 : Idx → Fin (m^3) := fun x => ec (x.1.1, x.2.1)
  let g : Fin (m^3 * m^2) → Fin (m^3) := fun x => g0 (e x)
  let f : Fin (m^3 * m^2) → Fin (m^3) := fun x => f0 (e x)
  refine ⟨g, f, ?_, ?_, ?_, ?_⟩
  · intro a
    calc
      (Finset.univ.filter fun x => g x = a).card
          = (Finset.univ.filter fun y : Idx => g0 y = a).card :=
            matroid_hidden_balanced_intermediate_incidence_witness_card_filter_equiv e g0 a
      _ = m^2 := matroid_hidden_balanced_intermediate_incidence_witness_g0_card m ec a
  · intro b
    calc
      (Finset.univ.filter fun x => f x = b).card
          = (Finset.univ.filter fun y : Idx => f0 y = b).card :=
            matroid_hidden_balanced_intermediate_incidence_witness_card_filter_equiv e f0 b
      _ = m^2 := matroid_hidden_balanced_intermediate_incidence_witness_f0_card m ec b
  · have hP : ∀ z : Fin (m^3) × Fin (m^3),
        (∃ x, g x = z.1 ∧ f x = z.2) ↔
        (∃ y : Idx, g0 y = z.1 ∧ f0 y = z.2) := by
      intro z
      constructor
      · rintro ⟨x, h1, h2⟩
        exact ⟨e x, h1, h2⟩
      · rintro ⟨y, h1, h2⟩
        refine ⟨e.symm y, ?_, ?_⟩
        · dsimp [g]
          simpa using h1
        · dsimp [f]
          simpa using h2
    calc
      (Finset.univ.filter fun z : Fin (m^3) × Fin (m^3) =>
          ∃ x, g x = z.1 ∧ f x = z.2).card
          = (Finset.univ.filter fun z : Fin (m^3) × Fin (m^3) =>
              ∃ y : Idx, g0 y = z.1 ∧ f0 y = z.2).card := by
              apply congrArg Finset.card
              apply Finset.filter_congr
              intro z _
              exact hP z
      _ = (m^3)*m := by
        simpa [g0, f0] using
          matroid_hidden_balanced_intermediate_incidence_witness_cells_card m hm ec
  · intro x
    obtain ⟨q, hqne, hgq, hfq⟩ :=
      matroid_hidden_balanced_intermediate_incidence_witness_prod_repetition m hm ec (e x)
    refine ⟨e.symm q, ?_, ?_, ?_⟩
    · intro hxy
      apply hqne
      simpa using congrArg e hxy
    · simpa [g, g0] using hgq
    · simpa [f, f0] using hfq
