import AFTD.Prelude

/-!
# load_bounded_prior_aware_contention_value

Topic: online_algorithms   Node: 7feca6012dad

Provenance: original. Related work: knowledgebase

For order j ≥ 2, integer capacity k ≥ 1, and load bound mu > 0, the prior-aware contention value A_j(k,mu) is the supremum of c in [0,1] such that for every n ≥ k, marginal vector x in [0,1]^n with sum at most mu, and every j-wise independent activation law with marginals x, there exists an offline randomized selector S ⊆ R with |S| ≤ k selecting each item i with positive marginal with probability at least c * x_i.
-/

/-- The supremum of c in [0,1] guaranteed when the selector can depend on the j-wise independent activation law of total load at most mu. -/
noncomputable def load_bounded_prior_aware_contention_value (j k : ℕ) (μ : ℝ) : ℝ :=
  sSup {c : ℝ | c ∈ Set.Icc 0 1 ∧
    ∀ (n : ℕ), k ≤ n → ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc 0 1) → (∑ i, x i) ≤ μ →
      ∀ P : Finset (Fin n) → ℝ, (∀ R, 0 ≤ P R) → (∑ R, P R) = 1 →
        (∀ J : Finset (Fin n), J.card ≤ max 1 j →
          (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), P R) = ∏ i ∈ J, x i) →
        ∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
          (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
          (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
          ∀ i : Fin n, 0 < x i → c * x i ≤
            ∑ R : Finset (Fin n), P R * (∑ S ∈ Finset.univ.filter (fun S => i ∈ S), σ R S)}
