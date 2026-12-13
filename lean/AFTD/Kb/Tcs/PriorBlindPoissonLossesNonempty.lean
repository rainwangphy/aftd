import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindPoissonLosses
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindUniformContentionValueBounds
import AFTD.Kb.Tcs.PriorBlindExactPoissonMinimax

/-!
# prior_blind_poisson_losses_nonempty

Topic: online_algorithms   Node: b9c87b493a79

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

For every independence order t ≥ 2 and capacity k ≥ 1 there is at least one admissible finite weighted count law, hence the set of Poisson losses is nonempty. The witness comes from the parameter-k moment law (two copies of the order-t seed law per unit of capacity) together with its loss value.
-/

open Finset
set_option maxHeartbeats 2200000

/-- The set of admissible Poisson losses is nonempty for every order t ≥ 2 and capacity k ≥ 1. -/
theorem prior_blind_poisson_losses_nonempty (t k : ℕ) (ht : 2 ≤ t) (hk : 1 ≤ k) :
    (prior_blind_poisson_losses t k).Nonempty := by
  by_contra empty
  have ub : (-1:ℝ) ∈ upperBounds (prior_blind_poisson_losses t k) :=
    fun _ hv => False.elim (empty ⟨_,hv⟩)
  have := (prior_blind_exact_poisson_minimax t k ht hk).2 ub
  linarith [(prior_blind_uniform_contention_value_bounds t k).2]
