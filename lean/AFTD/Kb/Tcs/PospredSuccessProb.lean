import AFTD.Prelude
import AFTD.Kb.Tcs.PospredSelectProb

/-!
# pospred_success_prob

Topic: online_algorithms   Node: fbda2f391608

Provenance: formalization of a published result. Source: arXiv:2612.13514 Section E.3

For natural numbers n, tau_star, tau_beta, t_hat, real beta, and hypothesis hn : 0 < n, pospred_success_prob n tau_star tau_beta t_hat beta hn is the probability that PosPred selects the best candidate (the candidate of rank 0 arriving at position sigma.symm 0), averaged uniformly over all permutations sigma of Fin n, defined as (1 / n!) * ∑_{sigma} pospred_select_prob at position sigma.symm 0.
-/

open scoped BigOperators Classical in
/-- Success probability of PosPred: probability of selecting the best candidate under uniform arrival permutations. -/
noncomputable def pospred_success_prob (n tau_star tau_beta t_hat : ℕ) (beta : ℝ) (hn : 0 < n) : ℝ := (1 : ℝ) / (Nat.factorial n : ℝ) *
    ∑ σ : Equiv.Perm (Fin n),
      pospred_select_prob n tau_star tau_beta t_hat beta σ (σ.symm ⟨0, hn⟩)
