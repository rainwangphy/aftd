import AFTD.Prelude

/-!
# odd_prime_odd_count

Topic: graphs   Node: bb5d2291b0a6

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

If Y is a nonempty finite set of odd integers between 3 and R inclusive, then 2|Y|+1 ≤ R.
-/

theorem odd_prime_odd_count (R : ℕ) (Y : Finset ℕ)
    (h : ∀ y ∈ Y, Odd y ∧ 3 ≤ y ∧ y ≤ R) (hn : Y.Nonempty) :
    2*Y.card+1 ≤ R := by
  have cnt : Y.card ≤ (R-1)/2 := by
    rw [← Finset.card_range ((R-1)/2)]
    apply Finset.card_le_card_of_injOn (fun y => y / 2 - 1)
    · intro y hy
      obtain ⟨⟨k,hk⟩,hl,hu⟩ := h y hy
      apply Finset.mem_range.mpr
      change y/2-1 < (R-1)/2
      omega
    intro x hx y hy heq
    obtain ⟨⟨i,hi⟩,hl,_⟩ := h x hx
    obtain ⟨⟨j,hj⟩,hl',_⟩ := h y hy
    change x / 2 - 1 = y / 2 - 1 at heq
    omega
  obtain ⟨x,hx⟩ := hn
  obtain ⟨_,hl,hu⟩ := h x hx
  omega
