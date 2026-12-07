import AFTD.Prelude

/-!
# finite_hall_deficiency_saturates_prior_matching

Topic: combinatorics   Node: 6e21edd1dd7c

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

If a set S contains one new request t, all its other requests belong to an injectively matched prior set, and S has fewer neighboring resources than requests, then each neighbor of S is the assigned resource of some member of S other than t.
-/

open Classical in
theorem finite_hall_deficiency_saturates_prior_matching
    {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (P S : Finset α) (t : α) (f : α → β) (E : α → β → Prop)
    (htP : t ∉ P) (htS : t ∈ S) (hSP : S ⊆ insert t P)
    (hinj : Set.InjOn f (P : Set α)) (hmatch : ∀ i ∈ P, E i (f i))
    (hsmall : (Finset.univ.filter (fun j : β => ∃ i ∈ S, E i j)).card < S.card) :
    ∀ i ∈ S, ∀ j, E i j → ∃ v ∈ S, v ≠ t ∧ f v = j := by
  classical
  let R := S.erase t
  let N := Finset.univ.filter (fun j : β => ∃ i ∈ S, E i j)
  have hRP : R ⊆ P := by
    intro x hx
    have hx' := Finset.mem_erase.mp hx
    have hx'' := hSP hx'.2
    simpa [hx'.1] using hx''
  have hsub : R.image f ⊆ N := by
    intro j hj
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, (Finset.mem_erase.mp hv).2, hmatch v (hRP hv)⟩
  have hcard : (R.image f).card = R.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    exact hinj (hRP ha) (hRP hb) hab
  have hN : N.card ≤ (R.image f).card := by
    rw [hcard]
    have h := Finset.card_erase_add_one htS
    change R.card + 1 = S.card at h
    change N.card < S.card at hsmall
    omega
  have heq : R.image f = N := Finset.eq_of_subset_of_card_le hsub hN
  intro i hi j hij
  have hj : j ∈ N := by
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hi, hij⟩
  rw [← heq] at hj
  obtain ⟨v, hv, hvj⟩ := Finset.mem_image.mp hj
  exact ⟨v, (Finset.mem_erase.mp hv).2, (Finset.mem_erase.mp hv).1, hvj⟩
