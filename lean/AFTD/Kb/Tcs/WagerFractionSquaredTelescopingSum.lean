import AFTD.Prelude
import AFTD.Kb.Tcs.WagerFractionSquaredLeTelescoping

/-!
# wager_fraction_squared_telescoping_sum

Topic: computability   Node: 81d799805691

Provenance: helper lemma. arXiv:2611.31004 Lemma 2

For any sequence Q : ℕ → ℚ of rational numbers such that Q 0 = 0, Q t ≤ Q (t + 1) for all t, and Q (t + 1) - Q t ≤ 1/2 for all t, any sequence h : ℕ → ℚ such that for all t, (h t)^2 ≤ (Q (t + 1) - Q t) / (4 * (1 + Q t)^2), and any natural number n, the partial sum ∑_{t=0}^{n-1} (h t)^2 ≤ 1/2.
-/

/-- Telescoping sum bound for squared wager fractions: the sum of squared fractions is at most 1/2. -/
lemma wager_fraction_squared_telescoping_sum (Q : ℕ → ℚ) (hQ0 : Q 0 = 0)
    (hQ_mono : ∀ t, Q t ≤ Q (t + 1))
    (hQ_step : ∀ t, Q (t + 1) - Q t ≤ 1 / 2)
    (h : ℕ → ℚ)
    (hh : ∀ t, (h t)^2 ≤ (Q (t + 1) - Q t) / (4 * (1 + Q t)^2))
    (n : ℕ) :
    ∑ t ∈ Finset.range n, (h t)^2 ≤ 1 / 2 := by
  have hQ_nonneg : ∀ t, 0 ≤ Q t := by
    intro t
    induction t with
    | zero => simp [hQ0]
    | succ t ih => exact le_trans ih (hQ_mono t)
  have hterm : ∀ t, (h t)^2 ≤ (1 / (1 + Q t) - 1 / (1 + Q (t + 1))) / 2 := by
    intro t
    exact le_trans (hh t) (wager_fraction_squared_le_telescoping (Q t) (Q (t + 1))
      (hQ_nonneg t) (hQ_mono t) (hQ_step t))
  calc
    ∑ t ∈ Finset.range n, (h t)^2
        ≤ ∑ t ∈ Finset.range n, (1 / (1 + Q t) - 1 / (1 + Q (t + 1))) / 2 :=
          Finset.sum_le_sum (fun t _ => hterm t)
    _ = (1 / (1 + Q 0) - 1 / (1 + Q n)) / 2 := by
          rw [← Finset.sum_div]
          congr 1
          exact Finset.sum_range_sub' (fun t => 1 / (1 + Q t)) n
    _ ≤ 1 / 2 := by
          have h0 : 1 / (1 + Q 0) = 1 := by simp [hQ0]
          have hn : 0 ≤ 1 / (1 + Q n) := by
            have : 0 < 1 + Q n := by linarith [hQ_nonneg n]
            positivity
          rw [h0]
          linarith
