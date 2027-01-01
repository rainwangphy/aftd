import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ApsMarginGuarantee

/-!
# sup_margin_aps_ratio

Topic: fair_division   Node: 10e6ccc0bb75

Provenance: formalization of a published result. Source: scout/2612-42896-approximate-aps-allocations-for-xos-valuations-by-maximizin.md:316

The supremum ratio for margin-maximizing APS allocations is the supremum of all ratios ρ in (0, 1] that satisfy the margin-APS guarantee under XOS valuations.
-/

/-- The supremum approximation ratio for margin-maximizing APS allocations under XOS valuations. -/
noncomputable def sup_margin_aps_ratio : ℝ :=
  sSup {ρ : ℝ | 0 < ρ ∧ ρ ≤ 1 ∧ aps_margin_guarantee ρ}
