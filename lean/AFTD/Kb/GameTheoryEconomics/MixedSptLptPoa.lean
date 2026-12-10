import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMixedSptLptPureNe
import AFTD.Kb.GameTheoryEconomics.MixedSptLptTotalCompletionTime
import AFTD.Kb.GameTheoryEconomics.OptimalTotalCompletionTime
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_spt_lpt_poa

Topic: equilibria   Node: d01ea4ab6ab9

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:213

For natural numbers m and h, mixed_spt_lpt_poa m h is defined as the real supremum (sSup) of the set of all r : ℝ such that there exist n : ℕ with 0 < n, processing times p : Fin n → ℝ with (∀ j, 0 < p j) and Monotone p, a strategy profile σ : Fin n → Fin m satisfying is_mixed_spt_lpt_pure_ne h p σ, with r = mixed_spt_lpt_total_completion_time h p σ / optimal_total_completion_time m n p.
-/

open scoped Classical in
/-- Pure price of anarchy for total completion time in the mixed SPT-LPT scheduling game. -/
noncomputable def mixed_spt_lpt_poa (m h : ℕ) : ℝ := sSup { r : ℝ | ∃ (n : ℕ) (hn : 0 < n) (p : Fin n → ℝ) (hp : ∀ j, 0 < p j) (hp_mono : Monotone p)
    (σ : Fin n → Fin m) (hσ : is_mixed_spt_lpt_pure_ne h p σ),
    r = mixed_spt_lpt_total_completion_time h p σ / optimal_total_completion_time m n p }
