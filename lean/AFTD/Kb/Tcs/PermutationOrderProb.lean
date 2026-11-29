import AFTD.Prelude

/-!
# permutation_order_prob

Topic: information   Node: 507d70b57bac

Provenance: formalization of a published result. Source: arXiv:2605.15063

For natural numbers n and m, permutation_order_prob n m is the real probability that a uniformly random permutation in S_n has order m, defined as the number of permutations σ : Equiv.Perm (Fin n) of order m coerced to ℝ divided by (n.factorial : ℝ).
-/

/-- The real probability that a uniformly random permutation in S_n has order m. -/
noncomputable def permutation_order_prob (n : ℕ) (m : ℕ) : ℝ := ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => orderOf σ = m)).card : ℝ) / (n.factorial : ℝ)
