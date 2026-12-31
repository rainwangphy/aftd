import AFTD.Prelude

/-!
# exists_pair_injective_on_both

Topic: graphs   Node: f91113708318

Provenance: helper lemma. arXiv:2612.46373 Lemma 2.4 (proof step)

Given a finite set s and two functions f, g : α → β whose images on s each have cardinality at least 2, there exist two distinct elements x, y ∈ s such that f x ≠ f y and g x ≠ g y.
-/

/-- Two functions with image size at least 2 on a finite set have a pair of elements on which both are injective. -/
lemma exists_pair_injective_on_both
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f g : α → β)
    (hf : 2 ≤ (s.image f).card) (hg : 2 ≤ (s.image g).card) :
    ∃ x y : α, x ∈ s ∧ y ∈ s ∧ x ≠ y ∧ f x ≠ f y ∧ g x ≠ g y := by
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hf
  rw [Finset.mem_image] at hu hv
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  by_cases hgxy : g x = g y
  · obtain ⟨u', v', hu', hv', huv'⟩ := Finset.one_lt_card_iff.mp hg
    rw [Finset.mem_image] at hu' hv'
    obtain ⟨z1, hz1, rfl⟩ := hu'
    obtain ⟨z2, hz2, rfl⟩ := hv'
    have : ∃ z ∈ s, g z ≠ g x := by
      by_cases h : g z1 = g x
      · refine ⟨z2, hz2, ?_⟩
        intro h2
        exact huv' (h.trans h2.symm)
      · exact ⟨z1, hz1, h⟩
    obtain ⟨z, hz, hgz⟩ := this
    by_cases hfz : f z = f x
    · refine ⟨y, z, hy, hz, ?_, ?_, ?_⟩
      · rintro rfl
        exact huv hfz.symm
      · intro h
        exact huv (hfz.symm.trans h.symm)
      · rw [← hgxy]
        exact hgz.symm
    · refine ⟨x, z, hx, hz, ?_, ?_, hgz.symm⟩
      · rintro rfl
        exact hfz rfl
      · exact Ne.symm hfz
  · refine ⟨x, y, hx, hy, ?_, huv, hgxy⟩
    rintro rfl
    exact huv rfl
