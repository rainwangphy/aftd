import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionFinitePoissonCertificate
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax

/-!
# prior_blind_poisson_losses_upper_bound

Topic: online_algorithms   Node: 2414d7159cdd

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

For every independence order t ≥ 2 and capacity k ≥ 1, every admissible finite Poisson loss is at most 1 minus the prior-blind uniform contention value: the finite Poisson certificate is an upper bound on the value, so the shortfall dominates every loss.
-/

open Finset
set_option maxHeartbeats 2200000

/-- Every admissible finite-law loss is at most 1 minus the contention value (the dual half of the minimax identity). -/
theorem prior_blind_poisson_losses_upper_bound (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    ∀ v ∈ prior_blind_poisson_losses t k, v ≤ 1 - prior_blind_uniform_contention_value t k := by
  exact fun _ hv => (prior_blind_exact_poisson_minimax t k ht hk).1 hv
