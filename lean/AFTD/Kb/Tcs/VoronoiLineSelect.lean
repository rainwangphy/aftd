import AFTD.Prelude

/-!
# voronoi_line_select

Topic: combinatorics   Node: f53f9b55ffa1

Provenance: helper lemma. Exact worst-case scores in the one-round discrete Voronoi game on a line, v1.0 (https://joshuawicoff.com/voronoi-game-line/Voronoi-Line-v1.0.pdf), submitted by @jowicoff in rainwangphy/aftd-platform issue #9, Theorem 1, selection of the largest guarantees.

Given natural weights f on a finite set s of natural indices with sum at least |s|a+b, for h ≤ |s| some h indices have total weight at least ha+min(h,b).
-/

theorem voronoi_line_select (s : Finset ℕ) (f : ℕ → ℕ) (h a b : ℕ)
    (hh : h ≤ s.card) (hs : s.card * a + b ≤ ∑ i ∈ s, f i) :
    ∃ t ⊆ s, t.card = h ∧ h * a + min h b ≤ ∑ i ∈ t, f i := by
  let u := s.filter (fun i => a < f i)
  have hu : u ⊆ s := Finset.filter_subset _ _
  by_cases hc : h ≤ u.card
  · obtain ⟨t, htu, ht⟩ := Finset.exists_subset_card_eq hc
    refine ⟨t, htu.trans hu, ht, ?_⟩
    have hlarge : ∀ i ∈ t, a + 1 ≤ f i := by
      intro i hi
      exact Nat.succ_le_of_lt (Finset.mem_filter.mp (htu hi)).2
    have hsum := Finset.card_nsmul_le_sum t f (a + 1) hlarge
    rw [nsmul_eq_mul, ht, Nat.mul_add, Nat.mul_one] at hsum
    exact (Nat.add_le_add (le_refl _) (min_le_left h b)).trans hsum
  · obtain ⟨t, hut, hts, ht⟩ :=
      Finset.exists_subsuperset_card_eq hu (lt_of_not_ge hc).le hh
    refine ⟨t, hts, ht, ?_⟩
    have hsmall : ∀ i ∈ s \ t, f i ≤ a := by
      intro i hi
      obtain ⟨his, hit⟩ := Finset.mem_sdiff.mp hi
      exact le_of_not_gt fun hgt => hit (hut (Finset.mem_filter.mpr ⟨his, hgt⟩))
    have hsum := Finset.sum_le_card_nsmul (s \ t) f a hsmall
    rw [nsmul_eq_mul] at hsum
    change (∑ i ∈ s \ t, f i) ≤ (s \ t).card * a at hsum
    rw [← Finset.sum_sdiff hts, ← Finset.card_sdiff_add_card_eq_card hts,
      Nat.add_mul, ht] at hs
    omega
