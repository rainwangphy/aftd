import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.GraphIndepTradeoffRadius
import AFTD.Kb.Tcs.GraphIndepTradeoffOrdered
import AFTD.Kb.Tcs.GraphIndepTradeoffOrderedBound

/-!
# graph_indep_complement_growth_tradeoff

Topic: graphs   Node: 4b308eb94b2c

Provenance: original. Related work: V. Gubarev, PC-polynomial of graph, arXiv:1808.03932, §8.2, Corollary 8.5, Example 8.2 and the last Problem 13.7 on p. 105. This joint finite inequality is proposed here to give both conjectured asymptotics.

For every natural n ≥ 1, every simple graph G on Fin n and all real r,s such that IsGraphIndepRadius G r and IsGraphIndepRadius Gᶜ s, put X = 1/r − 1 and Y = 1/s − 1. Then the minimum of X + Y exp(−X/Y) and Y + X exp(−Y/X) is at most n − 1, with n viewed as real. Here Gᶜ is the simple graph complement. The radii are the first positive zeros of the respective signed independence polynomials, positive strictly to the left starting at zero. Use Lean real division, so a quotient with denominator zero is zero.
-/

theorem graph_indep_complement_growth_tradeoff
    {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) (r s : ℝ)
    (hr : IsGraphIndepRadius G r) (hs : IsGraphIndepRadius Gᶜ s) :
    let X := r⁻¹ - 1
    let Y := s⁻¹ - 1
    min (X + Y * Real.exp (-(X / Y))) (Y + X * Real.exp (-(Y / X))) ≤ (n : ℝ) - 1 := by
  obtain ⟨hg,hx⟩ := graph_indep_tradeoff_radius hn G r hr
  obtain ⟨hc,hy⟩ := graph_indep_tradeoff_radius hn Gᶜ s hs
  obtain ⟨H,hH,hC,ho⟩ := graph_indep_tradeoff_ordered hg hc
  exact graph_indep_tradeoff_ordered_bound hn ho hH hC hx hy
