import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindPoissonLossesUpperBound
import AFTD.Kb.Tcs.PriorBlindPoissonLossesNonempty
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax

/-!
# prior_blind_poisson_losses_value_le_sSup

Topic: online_algorithms   Node: b33ada7e65c7

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

For every independence order t ≥ 2 and capacity k ≥ 1, the minimax shortfall 1 minus the prior-blind uniform contention value is at most the supremum of the admissible Poisson losses: the admissible finite weighted count laws can drive the expected loss arbitrarily close to the dual-certificate bound, so the finite Poisson certificate is tight.
-/

open Finset
set_option maxHeartbeats 2200000

/-- Primal half of the minimax identity: the shortfall never exceeds the supremum of the admissible Poisson losses. -/
theorem prior_blind_poisson_losses_value_le_sSup (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    1 - prior_blind_uniform_contention_value t k ≤ sSup (prior_blind_poisson_losses t k) := by
  have h := prior_blind_exact_poisson_minimax t k ht hk
  exact h.2 (fun _ hv => le_csSup ⟨_,h.1⟩ hv)
