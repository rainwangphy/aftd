import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMaxRadius
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingRadiusBounds
import AFTD.Kb.Tcs.SkiBiddingPositiveTest
import AFTD.Kb.Tcs.SkiBiddingPositiveSkiGap
import AFTD.Kb.Tcs.OnlineBiddingEightNineRadiusLower
import AFTD.Kb.Tcs.SkiBiddingSharpGapLower
import AFTD.Kb.Tcs.SkiBiddingSharpGapUpper

/-!
# ski_bidding_sharp_perron_gap

Topic: online_algorithms   Node: a77a1309d555

Provenance: original. Related work: AFTD conjecture OP-3623 on arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. The paper gives the spectral characterizations and finite bounds. AFTD OP-3377 proves a cubic gap for the ski equations. The proposed sharp constants for the two fixed-length maxima are additional conjectures.

As n tends to infinity through natural numbers, both real sequences 9 n² (3 − ski_bidding_max_radius true n)³ and n² (4 − ski_bidding_max_radius false n)³ converge to 64 π² (Real.log 2)². The first maximum uses multislope ski tables of length n and the second uses online-bidding tables of length n.
-/

theorem ski_bidding_sharp_perron_gap :
    Filter.Tendsto (fun n : ℕ => 9 * (n : ℝ)^2 * (3 - ski_bidding_max_radius true n)^3)
      Filter.atTop (nhds (64 * Real.pi^2 * (Real.log 2)^2)) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ)^2 * (4 - ski_bidding_max_radius false n)^3)
      Filter.atTop (nhds (64 * Real.pi^2 * (Real.log 2)^2)) := by
  constructor
  · apply tendsto_order.mpr
    exact ⟨fun b h => (ski_bidding_sharp_gap_lower b h).mono (fun _ a => a.1),
      fun b h => (ski_bidding_sharp_gap_upper b h).mono (fun _ a => a.1)⟩
  · apply tendsto_order.mpr
    exact ⟨fun b h => (ski_bidding_sharp_gap_lower b h).mono (fun _ a => a.2),
      fun b h => (ski_bidding_sharp_gap_upper b h).mono (fun _ a => a.2)⟩
