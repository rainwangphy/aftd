import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MarginApsGuarantee

/-!
# optimal_margin_aps_ratio

Topic: fair_division   Node: 6d43126e7b72

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 3, p. 6

The optimal approximation ratio for margin-maximizing APS allocations is the supremum of all ratios ρ in (0, 1] that satisfy the margin-APS guarantee under XOS valuations.
-/

/-- The supremum of approximation ratios rho in (0, 1] satisfying the margin-APS guarantee. -/
noncomputable def optimal_margin_aps_ratio : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ ρ ≤ 1 ∧ margin_aps_guarantee ρ}
