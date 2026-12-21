import AFTD.Prelude

/-!
# load_bounded_prior_blind_contention_value

Topic: online_algorithms   Node: 13d27a530fe6

Provenance: original. Related work: knowledgebase

For order j ≥ 2, integer capacity k ≥ 1, and load bound mu > 0, the prior-blind uniform contention value B_j(k,mu) is the supremum of c in [0,1] such that for every n ≥ k and marginal vector x in [0,1]^n with sum at most mu, there exists an offline randomized selector S ⊆ R with |S| ≤ k selecting each item i with positive marginal with probability at least c * x_i under all j-wise independent activation laws with marginals x.
-/

/-- The supremum of c in [0,1] guaranteed by a single offline selector for all j-wise independent laws of total load at most mu. -/
noncomputable def load_bounded_prior_blind_contention_value (j k : ℕ) (μ : ℝ) : ℝ :=
  sSup {c : ℝ | c ∈ Set.Icc 0 1 ∧
    ∀ (n : ℕ), k ≤ n → ∀ x : Fin n → ℝ,
      (∀ i, x i ∈ Set.Icc 0 1) → (∑ i, x i) ≤ μ →
      ∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
        (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
        (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
        ∀ P : Finset (Fin n) → ℝ, (∀ R, 0 ≤ P R) → (∑ R, P R) = 1 →
          (∀ J : Finset (Fin n), J.card ≤ max 1 j →
            (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), P R) = ∏ i ∈ J, x i) →
          ∀ i : Fin n, 0 < x i → c * x i ≤
            ∑ R : Finset (Fin n), P R * (∑ S ∈ Finset.univ.filter (fun S => i ∈ S), σ R S)}
