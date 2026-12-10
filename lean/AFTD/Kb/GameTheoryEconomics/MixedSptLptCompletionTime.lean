import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedSptLptPriority

/-!
# mixed_spt_lpt_completion_time

Topic: equilibria   Node: 44aa8dae9589

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:197

Given natural numbers n and m, a threshold h : ℕ, processing times p : Fin n → ℝ, strategy profile σ : Fin n → Fin m, and job j : Fin n, mixed_spt_lpt_completion_time h p σ j is defined as p j plus the sum over k : Fin n of if σ k = σ j ∧ mixed_spt_lpt_priority h p (σ j) k j then p k else 0.
-/

open scoped Classical in
/-- Completion time of job j under strategy profile σ in the mixed SPT-LPT scheduling game. -/
noncomputable def mixed_spt_lpt_completion_time {n m : ℕ} (h : ℕ) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) (j : Fin n) : ℝ := p j + ∑ k : Fin n, if σ k = σ j ∧ mixed_spt_lpt_priority h p (σ j) k j then p k else 0
