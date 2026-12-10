import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedSptLptCompletionTime

/-!
# mixed_spt_lpt_total_completion_time

Topic: equilibria   Node: e76437d98885

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:211

Given natural numbers n and m, a threshold h : ℕ, processing times p : Fin n → ℝ, and strategy profile σ : Fin n → Fin m, mixed_spt_lpt_total_completion_time h p σ is defined as the sum over j : Fin n of mixed_spt_lpt_completion_time h p σ j.
-/

/-- Total completion time of a strategy profile σ in the mixed SPT-LPT scheduling game. -/
noncomputable def mixed_spt_lpt_total_completion_time {n m : ℕ} (h : ℕ) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : ℝ := ∑ j : Fin n, mixed_spt_lpt_completion_time h p σ j
