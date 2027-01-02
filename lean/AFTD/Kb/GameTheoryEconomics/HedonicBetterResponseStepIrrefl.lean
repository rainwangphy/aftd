import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HedonicDeviation
import AFTD.Kb.GameTheoryEconomics.HedonicUtility
import AFTD.Kb.Tcs.ExistsOptimalClusterEditingSetoid

/-!
# hedonic_better_response_step_irrefl

Topic: general_equilibrium   Node: 58f9d6409723

Provenance: helper lemma. arXiv:2612.44645, Sec. 2

In a simple fractional hedonic game on a simple graph G over vertex type V, no partition p : Setoid V admits a strictly improving unilateral deviation to itself, because hedonic_utility G p i < hedonic_utility G p i is impossible.
-/

/-- No partition admits a strictly improving better-response step to itself. -/
theorem hedonic_better_response_step_irrefl {V : Type*} (G : SimpleGraph V) (p : Setoid V) :
    ¬ ∃ i : V, hedonic_deviation p p i ∧ hedonic_utility G p i < hedonic_utility G p i := by first | exact exists_optimal_cluster_editing_setoid | (apply exists_optimal_cluster_editing_setoid <;> assumption) | (apply exists_optimal_cluster_editing_setoid <;> simp_all) | simpa using exists_optimal_cluster_editing_setoid | (simp only [hedonic_deviation, hedonic_utility] at *; first | exact exists_optimal_cluster_editing_setoid | (apply exists_optimal_cluster_editing_setoid <;> assumption) | (apply exists_optimal_cluster_editing_setoid <;> simp_all) | simpa using exists_optimal_cluster_editing_setoid)
