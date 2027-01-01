import AFTD.Prelude

/-!
# strong_odd_label_pairs

Topic: graphs   Node: 23031efa33e4

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §4, auxiliary representation. The private loop for an empty set is ignored by the reduced graph.

Any assignment T of at most two vertices to each vertex x can be encoded by unordered pairs on two copies of the vertex set. The first-copy entries are exactly the elements of T(x). A second-copy entry must equal the copy of x. There is no repeated first-copy entry.
-/

theorem strong_odd_label_pairs {V : Type*} [DecidableEq V] (T : V → Finset V)
    (small : ∀ x, (T x).card ≤ 2) :
    ∃ e : V → Sym2 (V ⊕ V),
      (∀ x y, Sum.inl y ∈ e x ↔ y ∈ T x) ∧
      (∀ x z, Sum.inr z ∈ e x → z=x) ∧
      (∀ x y, e x ≠ s(Sum.inl y,Sum.inl y)) := by
  have pick (x : V) : ∃ t : Sym2 (V ⊕ V),
      (∀ y, Sum.inl y ∈ t ↔ y ∈ T x) ∧
      (∀ z, Sum.inr z ∈ t → z=x) ∧ (∀ y, t ≠ s(Sum.inl y,Sum.inl y)) := by
    rcases (show (T x).card=0 ∨ (T x).card=1 ∨ (T x).card=2 from by
      have := small x
      omega) with h|h|h
    · exact ⟨s(Sum.inr x,Sum.inr x),by simp [Finset.card_eq_zero.mp h,Sym2.mem_iff]⟩
    · obtain ⟨y,hy⟩ := Finset.card_eq_one.mp h
      exact ⟨s(Sum.inl y,Sum.inr x),by simp [hy,Sym2.mem_iff]⟩
    obtain ⟨y,z,ne,eq⟩ := Finset.card_eq_two.mp h
    refine ⟨s(Sum.inl y,Sum.inl z),by simp [eq,Sym2.mem_iff],by simp [Sym2.mem_iff],?_⟩
    intro v hv
    simp only [Sym2.eq_iff,Sum.inl.injEq,or_self] at hv
    exact ne (hv.1.trans hv.2.symm)
  choose e he using pick
  exact ⟨e,fun x => (he x).1,fun x => (he x).2.1,fun x => (he x).2.2⟩
