import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedSptLptPriority
import AFTD.Kb.GameTheoryEconomics.MixedSptLptCompletionTime

/-!
# uniform_mixed_spt_lpt_completion_time

Topic: equilibria   Node: d5867949962a

Provenance: formalization of a published result. Source: arXiv:2612.13182 Sec. 3.1 Eq. (1)

Given natural numbers n and m, a speed vector s : Fin m → ℝ, a threshold h : ℕ, processing times p : Fin n → ℝ, a strategy profile σ : Fin n → Fin m, and a job index j : Fin n, uniform_mixed_spt_lpt_completion_time s h p σ j is the completion time of job j, defined as mixed_spt_lpt_completion_time h p σ j / s (σ j).
-/

/-- Completion time of a job on uniform machines under mixed SPT-LPT scheduling -/
noncomputable def uniform_mixed_spt_lpt_completion_time {n m : ℕ} (s : Fin m → ℝ) (h : ℕ) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) (j : Fin n) : ℝ := mixed_spt_lpt_completion_time h p σ j / s (σ j)
