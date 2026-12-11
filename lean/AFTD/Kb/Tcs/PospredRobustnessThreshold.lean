import AFTD.Prelude
import AFTD.Kb.Tcs.SecretaryQ

/-!
# pospred_robustness_threshold

Topic: online_algorithms   Node: d18f17612b7a

Provenance: formalization of a published result. Source: arXiv:2612.13514 Algorithm 3

For natural numbers n, tau_star and real number beta, pospred_robustness_threshold n tau_star beta is the maximum threshold tau in {tau_star, ..., n - 1} such that beta <= secretary_q n tau, defined via the supremum of the filtered finset.
-/

open scoped BigOperators Classical in
/-- The robustness threshold tau_beta in the PosPred algorithm. -/
noncomputable def pospred_robustness_threshold (n tau_star : ℕ) (beta : ℝ) : ℕ := ((Finset.Icc tau_star (n - 1)).filter (fun τ => beta ≤ secretary_q n τ)).sup id
