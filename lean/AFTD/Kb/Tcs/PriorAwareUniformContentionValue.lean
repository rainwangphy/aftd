import AFTD.Prelude

/-!
# prior_aware_uniform_contention_value

Topic: online_algorithms   Node: 275c41514e35

Provenance: original. Related work: knowledgebase

For integers k ≥ 1 and t ≥ 3, the prior-aware contention resolution value A_t(k) is the supremum of c in [0,1] such that for every n ≥ k and every marginal vector x in [0,1]^n with sum at most k, and for every t-wise independent law on active sets with marginals x, there exists an offline randomized selector S ⊆ R with |S| ≤ k selecting each item i with positive marginal with probability at least c * x_i.
-/

/-- The supremum of contention resolution guarantees c in [0,1] achievable when the offline randomized selector may be chosen separately for each t-wise independent law. -/
noncomputable def prior_aware_uniform_contention_value (t k : ℕ) : ℝ :=
  sSup {c : ℝ | c ∈ Set.Icc 0 1 ∧
    ∀ (n : ℕ), k ≤ n → ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc 0 1) → (∑ i, x i) ≤ k →
      ∀ μ : Finset (Fin n) → ℝ, (∀ R, 0 ≤ μ R) → (∑ R, μ R) = 1 →
        (∀ J : Finset (Fin n), J.card ≤ max 1 t →
          (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j) →
        ∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
          (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
          (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
          ∀ i : Fin n, 0 < x i → c * x i ≤
            ∑ R : Finset (Fin n), μ R * (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), σ R S)}
