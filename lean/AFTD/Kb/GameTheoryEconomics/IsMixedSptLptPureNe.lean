import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedSptLptPriority
import AFTD.Kb.GameTheoryEconomics.MixedSptLptCompletionTime

/-!
# is_mixed_spt_lpt_pure_ne

Topic: equilibria   Node: 703ffdef0028

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:204

Given natural numbers n and m, a threshold h : ℕ, processing times p : Fin n → ℝ, and strategy profile σ : Fin n → Fin m, is_mixed_spt_lpt_pure_ne h p σ is the proposition that for all j : Fin n and all i : Fin m, mixed_spt_lpt_completion_time h p σ j ≤ p j + ∑ k : Fin n, if σ k = i ∧ mixed_spt_lpt_priority h p i k j then p k else 0.
-/

open scoped Classical in
/-- Pure Nash equilibrium condition for the mixed SPT-LPT scheduling game on identical machines. -/
def is_mixed_spt_lpt_pure_ne {n m : ℕ} (h : ℕ) (p : Fin n → ℝ)
    (σ : Fin n → Fin m) : Prop := ∀ (j : Fin n) (i : Fin m),
    mixed_spt_lpt_completion_time h p σ j ≤
      p j + ∑ k : Fin n, if σ k = i ∧ mixed_spt_lpt_priority h p i k j then p k else 0
