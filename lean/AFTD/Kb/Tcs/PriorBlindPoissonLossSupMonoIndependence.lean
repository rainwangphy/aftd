import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindPoissonLossSupEqOneSubValue
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindUniformContentionValueMonoIndependence

/-!
# prior_blind_poisson_loss_sup_mono_independence

Topic: online_algorithms   Node: 7b75b6a3ac34

Provenance: helper lemma. knowledgebase

For any natural capacity k ≥ 1 and independence orders 2 ≤ t ≤ u, the supremum of prior_blind_poisson_losses u k is at most the supremum of prior_blind_poisson_losses t k.
-/

/-- The supremum of prior-blind Poisson losses is weakly nonincreasing in the independence order. -/
theorem prior_blind_poisson_loss_sup_mono_independence (t u k : ℕ) (ht : 2 ≤ t) (htu : t ≤ u) (hk : 1 ≤ k) :
    sSup (prior_blind_poisson_losses u k) ≤ sSup (prior_blind_poisson_losses t k) := by
  have hu : 2 ≤ u := le_trans ht htu
  rw [prior_blind_poisson_loss_sup_eq_one_sub_value u k hu hk]
  rw [prior_blind_poisson_loss_sup_eq_one_sub_value t k ht hk]
  have h := prior_blind_uniform_contention_value_mono_independence t u k htu
  linarith
