import AFTD.Prelude
import AFTD.Kb.Tcs.PospredAcceptProb
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# pospred_step_prob

Topic: online_algorithms   Node: d327c7cfd987

Provenance: formalization of a published result. Source: arXiv:2612.13514 Algorithm 3

For natural numbers n, tau_star, tau_beta, t_hat, real beta, permutation sigma of Fin n, and time t : Fin n, pospred_step_prob n tau_star tau_beta t_hat beta sigma t is pospred_accept_prob n tau_star tau_beta t_hat beta (t.val + 1) if candidate t is best so far under sigma (sigma t < sigma s for all s < t), and 0 otherwise.
-/

open scoped BigOperators Classical in
/-- Step acceptance probability of PosPred for candidate at time t under permutation sigma. -/
noncomputable def pospred_step_prob (n tau_star tau_beta t_hat : ℕ) (beta : ℝ)
    (σ : Equiv.Perm (Fin n)) (t : Fin n) : ℝ := if ∀ s ∈ Finset.Iio t, σ t < σ s then
    pospred_accept_prob n tau_star tau_beta t_hat beta (t.val + 1)
  else 0
