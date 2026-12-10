import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UniformMixedSptLptTotalCompletionTime

/-!
# is_centralized_optimal_schedule

Topic: equilibria   Node: 65029a864d21

Provenance: formalization of a published result. Source: arXiv:2612.13182 Sec. 3.1 and Lemma 1

Given natural numbers n and m, a speed vector s : Fin m → ℝ, processing times p : Fin n → ℝ, and a machine assignment τ : Fin n → Fin m, is_centralized_optimal_schedule s p τ is the proposition that for every alternative machine assignment τ' : Fin n → Fin m, the total completion time under τ with all m machines using SPT (uniform_mixed_spt_lpt_total_completion_time s m p τ) is at most that under τ' (uniform_mixed_spt_lpt_total_completion_time s m p τ').
-/

/-- Centralized optimal schedule for total completion time on uniform machines -/
def is_centralized_optimal_schedule {n m : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ)
    (τ : Fin n → Fin m) : Prop := ∀ τ' : Fin n → Fin m,
    uniform_mixed_spt_lpt_total_completion_time s m p τ ≤
      uniform_mixed_spt_lpt_total_completion_time s m p τ'
