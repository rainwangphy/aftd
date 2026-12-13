import AFTD.Prelude

/-!
# poisson_taylor_weight

Topic: online_algorithms   Node: 56c3f735462e

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

The coefficient of z^j in the degree-(t−1) Taylor polynomial at z = 1 of exp(a(z−1)); equivalently the weight carried by the count j in the unique law supported on {0,1,…,t−1} whose binomial moments of orders 0,…,t−1 equal a^j/j!.
-/

/-- The weight on the count j in the truncated Taylor (Newton) expansion of exp(a(z−1)) at z = 1. -/
noncomputable def poisson_taylor_weight (t : ℕ) (a : ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.Icc j (t - 1),
    a ^ i / (i.factorial : ℝ) * (-1 : ℝ) ^ (i - j) * (i.choose j : ℝ)
