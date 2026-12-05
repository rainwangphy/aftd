import AFTD.Prelude

/-!
# contention_resolution_value

Topic: online_algorithms   Node: 8c1fcb1c7230

Provenance: formalization of a published result. Source: arXiv:2612.01408 (Price of Ignorance in Pairwise-Independent Prophet Inequalities) and Mathematical Programming (Pairwise-independent contention resolution)

For t in {2, 3} and k >= 1, the contention resolution value c_t(k) is the infimum over all n >= k and all valid marginal vectors x with sum at most k, of the supremum over all offline randomized selectors, of the infimum over all t-wise-independent distributions on active sets R with marginals x and items i with x_i > 0, of the conditional selection probability Pr(i in S | i in R).
-/

/-- The minimax contention resolution guarantee c_t(k) against t-wise independent priors with given marginals. -/
noncomputable def contention_resolution_value (t k : ℕ) : ℝ := sInf { sSup { sInf { (∑ R : Finset (Fin n), ENNReal.toReal (D R) *
            ENNReal.toReal (∑ S ∈ Finset.univ.filter (i ∈ ·), sel R S)) / x i |
          (D : PMF (Finset (Fin n)))
          (_hD : ∀ J : Finset (Fin n), J.card ≤ t →
            (∑ R ∈ Finset.univ.filter (J ⊆ ·), D R) = ENNReal.ofReal (∏ j ∈ J, x j))
          (i : Fin n) (_hi : 0 < x i) } |
        (sel : Finset (Fin n) → PMF (Finset (Fin n)))
        (_hsel : ∀ R S, S ∈ (sel R).support → S ⊆ R ∧ S.card ≤ k) } |
    (n : ℕ) (_hn : k ≤ n) (x : Fin n → ℝ)
    (_hx : (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∑ i, x i ≤ (k : ℝ))) }
