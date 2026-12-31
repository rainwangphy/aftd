import AFTD.Prelude
import AFTD.Kb.Tcs.BookCrossingBound

/-!
# book_crossing_bound_zero_of_le_two_mul

Topic: graphs   Node: a35fac4cf59c

Provenance: formalization of a published result. Source: arXiv:2612.44632 Table 1 and Sec. 1.1

For all natural numbers n and k, if n ≤ 2k, then book_crossing_bound n k = 0.
-/

/-- For all n ≤ 2k, the complete graph crossing bound Z_k(n) is zero. -/
theorem book_crossing_bound_zero_of_le_two_mul (n k : ℕ) (h : n ≤ 2 * k) :
    book_crossing_bound n k = 0 := by
  unfold book_crossing_bound
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨h1, h2⟩ := hj
  have hj2 : j ≤ 2 := le_trans h2 (Nat.div_le_of_le_mul (by rwa [mul_comm]))
  interval_cases j
  · simp
  · have : n - k * 2 = 0 := Nat.sub_eq_zero_of_le (by rwa [mul_comm])
    simp [this]
