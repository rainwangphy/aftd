import AFTD.Prelude

/-!
# prior_blind_poisson_moment_law

Topic: online_algorithms   Node: 940349e07060

Provenance: helper lemma. step towards prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting

A finite list of nonnegative integer counts indexed by a finite type, with strictly positive real weights, whose weighted binomial moment of order j equals K^j/j! for every j < t. This is the moment-matching condition that defines the admissible Poisson laws of the contention problem, with the parameter K allowed to be an arbitrary real (not necessarily a natural number).
-/

/-- A finite weighted law on nonnegative integer counts matching the Poisson(K) binomial moments up to order t−1. -/
def prior_blind_poisson_moment_law (t : ℕ) (K : ℝ) {I : Type*} [Fintype I] (a : I → ℕ) (w : I → ℝ) : Prop := (∀ i, 0 < w i) ∧
  ∀ j : Fin t, ∑ i, w i * ((a i).choose j.val : ℝ) = K ^ j.val / (j.val.factorial : ℝ)
