import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniformMixedSptLptCompletionTime

/-!
# uniform_mixed_spt_lpt_total_completion_time

Topic: equilibria   Node: 1edec306e2d4

Provenance: formalization of a published result. Source: arXiv:2612.13182 Sec. 3.1

Given natural numbers n and m, a speed vector s : Fin m → ℝ, a threshold h : ℕ, processing times p : Fin n → ℝ, and a strategy profile σ : Fin n → Fin m, uniform_mixed_spt_lpt_total_completion_time s h p σ is the total completion time of the profile, defined as the sum over all jobs j : Fin n of uniform_mixed_spt_lpt_completion_time s h p σ j.
-/

/-- Total completion time of a strategy profile on uniform machines under mixed SPT-LPT -/
noncomputable def uniform_mixed_spt_lpt_total_completion_time {n m : ℕ} (s : Fin m → ℝ) (h : ℕ)
    (p : Fin n → ℝ) (σ : Fin n → Fin m) : ℝ := ∑ j : Fin n, uniform_mixed_spt_lpt_completion_time s h p σ j
