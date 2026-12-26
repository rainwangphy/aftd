import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_offline_cost_pos

Topic: online_algorithms   Node: 0d0ccea90d94

Provenance: helper lemma. step towards randomized_multislope_ski_rental_cubic_gap

For a multislope menu of length n and any positive horizon T, the offline optimal cost min_{0≤i≤n}(b i + l i * T) is strictly positive.
-/

/-- The offline cost is strictly positive at every positive horizon, because every b i and every l i is nonnegative for i ≤ n. -/
theorem multislope_offline_cost_pos (n : ℕ) (b l : ℕ → ℝ) (h : multislope_menu n b l)
    (T : ℝ) (hT : 0 < T) : 0 < multislope_offline_cost n b l T := by
  obtain ⟨hb, hl, hn, hm⟩ := h
  refine (Finset.lt_inf'_iff _).mpr ?_
  intro i hi
  have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rcases i.eq_zero_or_pos with rfl | hi
  · simpa [hb, hl] using hT
  have hi' := (hm 0 i hi hin).1
  rw [hb] at hi'
  have hli : 0 ≤ l i := by
    rcases hin.eq_or_lt with he | he
    · rwa [he]
    exact hn.trans (hm i n he le_rfl).2.le
  exact add_pos_of_pos_of_nonneg hi' (mul_nonneg hli hT.le)
