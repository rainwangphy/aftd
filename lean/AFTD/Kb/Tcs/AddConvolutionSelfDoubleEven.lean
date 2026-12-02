import AFTD.Prelude

/-!
# addConvolution_self_double_even

Topic: combinatorics   Node: 0f6c3fab0160

Provenance: helper lemma. arXiv:2611.38615 Lemma 4.1

In a finite additive abelian group of odd order, for any subset A of a subgroup H with complement B = H \ A, and any a in A, the representation count r_{B+B}(2a) is even.
-/

lemma addConvolution_self_double_even_helper_inj
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G)) {x y : G} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  classical
  have hdiff : (2 : ℕ) • (x - y) = 0 := by
    rw [nsmul_sub, h, sub_self]
  have h1 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.2 hdiff
  have h2 : addOrderOf (x - y) ∣ Fintype.card G := addOrderOf_dvd_card
  have hodd : ¬ 2 ∣ Fintype.card G := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.2 hG
  have hdiv : addOrderOf (x - y) = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h' | h'
    · exact h'
    · exfalso
      rw [h'] at h2
      exact hodd h2
  have h0 : x - y = 0 := AddMonoid.addOrderOf_eq_one_iff.1 hdiv
  exact sub_eq_zero.1 h0

lemma addConvolution_self_double_even_helper_card
    {α : Type*} (f : α → ℕ) (s : Finset (α × α))
    (h_symm : ∀ p, p ∈ s ↔ p.swap ∈ s)
    (h_diag : ∀ p ∈ s, f p.1 ≠ f p.2) :
    Even s.card := by
  classical
  let t := s.filter (fun p => f p.1 < f p.2)
  let u := s.filter (fun p => f p.2 < f p.1)
  have hu : u = t.map (Equiv.prodComm α α).toEmbedding := by
    ext ⟨x, y⟩
    simp only [u, t, Finset.mem_filter, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_prodComm]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(y, x), ?_, rfl⟩
      exact ⟨(h_symm (x, y)).mp h1, h2⟩
    · rintro ⟨⟨y', x'⟩, ⟨h1, h2⟩, h_eq⟩
      injection h_eq with hx hy
      subst hx hy
      exact ⟨(h_symm (y', x')).mp h1, h2⟩
  have h_card : t.card = u.card := by
    rw [hu, Finset.card_map]
  have h_disj : Disjoint t u := by
    rw [Finset.disjoint_filter]
    intro p _ hp1 hp2
    exact lt_asymm hp1 hp2
  have h_union : t ∪ u = s := by
    ext ⟨x, y⟩
    simp only [t, u, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hne : f x ≠ f y := h_diag (x, y) h
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  rw [Finset.exists_disjoint_union_of_even_card_iff]
  exact ⟨t, u, h_union, h_disj, h_card⟩

open scoped Pointwise in
open Classical in
/-- Representation counts r_{B+B}(2a) for a in A are even in odd-order abelian groups. -/
lemma addConvolution_self_double_even
    {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : Odd (Fintype.card G))
    (H : AddSubgroup G) (A : Finset G)
    (hA : (A : Set G) ⊆ H) (a : G) (ha : a ∈ A) :
    let B : Finset G := (H : Set G).toFinset \ A
    Even (B.addConvolution B (2 • a)) := by
  intro B
  unfold Finset.addConvolution
  apply addConvolution_self_double_even_helper_card (fun x => (Fintype.equivFin G x : ℕ))
  · intro ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.swap_prod_mk]
    rw [add_comm y x]
    tauto
  · rintro ⟨x, y⟩ h
    simp only [Finset.mem_filter, Finset.mem_product] at h
    intro heq
    have hxy : x = y := by
      apply (Fintype.equivFin G).injective
      exact Fin.ext heq
    have h2 : (2 : ℕ) • y = 2 • a := by
      rw [two_nsmul]
      exact hxy ▸ h.2
    have hya : y = a := addConvolution_self_double_even_helper_inj hG h2
    have haB : a ∈ B := hya ▸ h.1.2
    have hna : a ∉ B := fun haB => (Finset.mem_sdiff.mp haB).2 ha
    exact hna haB
