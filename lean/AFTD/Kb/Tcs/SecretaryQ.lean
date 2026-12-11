import AFTD.Prelude

/-!
# secretary_q

Topic: online_algorithms   Node: e09ee641e671

Provenance: formalization of a published result. Source: arXiv:2612.13514 Definition 23

For natural numbers n and tau, secretary_q n tau is the success probability q_n(tau) of the threshold policy with threshold tau in the classical secretary problem with n candidates, defined as (tau / n) * ∑_{t = tau + 1}^n 1 / (t - 1).
-/

open scoped BigOperators Classical in
/-- Success probability of threshold tau in the secretary problem with n candidates. -/
noncomputable def secretary_q (n tau : ℕ) : ℝ := (tau : ℝ) / (n : ℝ) * ∑ t ∈ Finset.Icc (tau + 1) n, (1 : ℝ) / ((t : ℝ) - 1)
