import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeRandomBound
import AFTD.Kb.Tcs.MultislopeHorizonObstruction
import AFTD.Kb.Tcs.MultislopeOfflineCostPos
import AFTD.Kb.Tcs.MultislopeHorizonObstructionCubicLower
import AFTD.Kb.Tcs.MultislopeOneCutCubicUpper
import AFTD.Kb.Tcs.MultislopeAllSizesCubicObstruction

/-!
# randomized_multislope_ski_rental_cubic_gap

Topic: online_algorithms   Node: 4c7b31044488

Provenance: formalization of a published result. Source: Tylor Meng, arXiv:2612.13287, §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=25 This is a finite certificate formulation of the rate question. The exponent and certificates are proposed here.

There are absolute real constants c>0 and C>0 such that for every natural n≥1 both assertions hold. For every pair of real sequences b,l on the naturals satisfying multislope_menu n b l, multislope_random_bound n b l holds at R=exp(1)−c/n^(2/3). This gives one finite probability mixture of schedules for all positive horizons. There also exist b,l satisfying multislope_menu n b l for which multislope_horizon_obstruction n b l holds at R=exp(1)−C/n^(2/3). This gives one finite distribution of positive horizons on which every schedule has expected cost strictly above R times expected offline cost. Both exponents are real.
-/

theorem randomized_multislope_ski_rental_cubic_gap :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (∀ b l : ℕ → ℝ, multislope_menu n b l →
        multislope_random_bound n b l (Real.exp 1 - c / (n : ℝ) ^ ((2 : ℝ) / 3))) ∧
      (∃ b l : ℕ → ℝ, multislope_menu n b l ∧
        multislope_horizon_obstruction n b l (Real.exp 1 - C / (n : ℝ) ^ ((2 : ℝ) / 3))) := by
  obtain ⟨C, hC, h⟩ := multislope_all_sizes_cubic_obstruction
  exact ⟨1/10000000, C, by norm_num, hC, fun n hn =>
    ⟨fun _ _ hm => multislope_one_cut_cubic_upper hn hm, h n hn⟩⟩
