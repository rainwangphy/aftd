import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeAllSizesCubicObstruction
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeHorizonObstruction

/-!
# multislope_horizon_obstruction_cubic_lower

Topic: online_algorithms   Node: d6a88d13d572

Provenance: helper lemma. step towards randomized_multislope_ski_rental_cubic_gap

There are C > 0 and a threshold N ≥ 1 such that for every n ≥ N there is a multislope menu of length n admitting a finite distribution of positive horizons which defeats every deterministic schedule at ratio exp(1) − C/n^(2/3) (Yao lower bound at the sharp cubic scale).
-/

/-- Analytic lower half: Yao obstruction at ratio exp 1 − C/n^(2/3) for an explicit menu of every length n ≥ N. -/
theorem multislope_horizon_obstruction_cubic_lower :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ b l : ℕ → ℝ, multislope_menu n b l ∧
        multislope_horizon_obstruction n b l (Real.exp 1 - C / (n : ℝ) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨C,hC,h⟩ := multislope_all_sizes_cubic_obstruction
  exact ⟨C,1,hC,le_rfl,h⟩
