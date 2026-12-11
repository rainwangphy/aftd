import AFTD.Prelude
import AFTD.Kb.Tcs.SecretaryQ

/-!
# pospred_accept_prob

Topic: online_algorithms   Node: c393e7363b1b

Provenance: formalization of a published result. Source: arXiv:2612.13514 Algorithm 3

For natural numbers n, tau_star, tau_beta, t_hat, real number beta, and arrival time t, pospred_accept_prob n tau_star tau_beta t_hat beta t is the probability that PosPred accepts candidate t conditional on candidate t being best so far: if t_hat <= tau_star, it accepts at t = t_hat with probability min 1 ((q_n(tau_star) - beta) / (q_n(tau_star) / t_hat - 1 / n)) and for t > tau_star with probability 1; if tau_star < t_hat <= tau_beta + 1, it accepts for t >= t_hat with probability 1; and if t_hat >= tau_beta + 2, it accepts at t = tau_beta + 1 with probability (beta - q_n(tau_beta + 1)) / (q_n(tau_beta) - q_n(tau_beta + 1)) and for t > tau_beta + 1 with probability 1.
-/

open scoped BigOperators Classical in
/-- Conditional acceptance probability of PosPred at time t given candidate t is best so far. -/
noncomputable def pospred_accept_prob (n tau_star tau_beta t_hat : ℕ) (beta : ℝ) (t : ℕ) : ℝ := if t_hat ≤ tau_star then
    if t = t_hat then
      min 1 ((secretary_q n tau_star - beta) / (secretary_q n tau_star / (t_hat : ℝ) - 1 / (n : ℝ)))
    else if tau_star < t then 1
    else 0
  else if t_hat ≤ tau_beta + 1 then
    if t_hat ≤ t then 1
    else 0
  else
    if t = tau_beta + 1 then
      (beta - secretary_q n (tau_beta + 1)) / (secretary_q n tau_beta - secretary_q n (tau_beta + 1))
    else if tau_beta + 1 < t then 1
    else 0
