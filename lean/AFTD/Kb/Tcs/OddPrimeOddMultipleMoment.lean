import AFTD.Prelude

/-!
# odd_prime_odd_multiple_moment

Topic: graphs   Node: 7bfb06566e5f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

A finite set Y of odd positive multiples of a positive integer d has sum at least d|Y|².
-/

theorem odd_prime_odd_multiple_moment (d : ℕ) (hd : 0 < d) (Y : Finset ℕ)
    (h : ∀ y ∈ Y, Odd y ∧ d ∣ y) :
    d*Y.card^2 ≤ ∑ y ∈ Y, y := by
  induction Y using Finset.induction_on_max with
  | empty => simp
  | insert r Y hs ih =>
    have hr : r ∉ Y := fun hh => (hs _ hh).false
    have sub : Y ⊆ insert r Y := Finset.subset_insert _ _
    let f (y : ℕ) := y / d / 2
    have hf (y : ℕ) (hy : y ∈ insert r Y) : y = d*(2*f y + 1) := by
      obtain ⟨ho,c,hc⟩ := h y hy
      rw [hc] at ho
      obtain ⟨k,hk⟩ := (Nat.odd_mul.mp ho).2
      unfold f
      rw [hc,Nat.mul_div_cancel_left _ hd,hk]
      congr 1
      omega
    have cnt : Y.card ≤ f r := by
      rw [← Finset.card_range (f r)]
      apply Finset.card_le_card_of_injOn f
      · intro y hy
        have hlt := hs y hy
        rw [hf y (sub hy),hf r (Finset.mem_insert_self _ _)] at hlt
        have := Nat.lt_of_mul_lt_mul_left hlt
        apply Finset.mem_range.mpr
        omega
      intro x hx y hy heq
      exact (hf x (sub hx)).trans (by rw [heq,← hf y (sub hy)])
    have low : d*(2*Y.card+1) ≤ r :=
      (Nat.mul_le_mul_left d (show 2*Y.card+1 ≤ 2*f r+1 by omega)).trans_eq
        (hf r (Finset.mem_insert_self _ _)).symm
    rw [Finset.card_insert_of_notMem hr,Finset.sum_insert hr]
    calc
      _ = d*(2*Y.card+1) + d*Y.card^2 := by ring
      _ ≤ _ := Nat.add_le_add low (ih (fun y hy => h y (sub hy)))
