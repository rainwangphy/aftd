import AFTD.Prelude
import AFTD.Kb.Tcs.PospredStepProb
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pospred_select_prob

Topic: online_algorithms   Node: 13013b04ceae

Provenance: formalization of a published result. Source: arXiv:2612.13514 Section E.3

For natural numbers n, tau_star, tau_beta, t_hat, real beta, permutation sigma of Fin n, and time t : Fin n, pospred_select_prob n tau_star tau_beta t_hat beta sigma t is the probability that PosPred selects candidate t under sigma, defined as pospred_step_prob at t times the product over all s < t of (1 - pospred_step_prob at s).
-/

open scoped BigOperators Classical in
/-- Probability that PosPred stops and selects candidate at time t under permutation sigma. -/
noncomputable def pospred_select_prob (n tau_star tau_beta t_hat : ℕ) (beta : ℝ)
    (σ : Equiv.Perm (Fin n)) (t : Fin n) : ℝ := pospred_step_prob n tau_star tau_beta t_hat beta σ t *
    ∏ s ∈ Finset.Iio t, (1 - pospred_step_prob n tau_star tau_beta t_hat beta σ s)
