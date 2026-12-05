import AFTD.Prelude

/-!
# prior_blind_contention_guarantee

Topic: online_algorithms   Node: 7edc019fc3f8

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

A constant c is guaranteed if for every admissible marginal vector there is a stochastic selector on active sets, chosen before any t-wise independent law with those marginals. It only selects active subsets of size at most k and selects every positive-marginal item with unconditional probability at least c times its marginal. An instance with no such item imposes no bound.
-/

open Finset Filter

def prior_blind_contention_guarantee (t k : ℕ) (c : ℝ) : Prop :=
  ∀ (n : ℕ), k ≤ n → ∀ x : Fin n → ℝ,
    (∀ i, x i ∈ Set.Icc 0 1) → (∑ i, x i) ≤ k →
    ∃ σ : Finset (Fin n) → Finset (Fin n) → ℝ,
      (∀ R S, 0 ≤ σ R S) ∧ (∀ R, (∑ S, σ R S) = 1) ∧
      (∀ R S, ¬(S ⊆ R ∧ S.card ≤ k) → σ R S = 0) ∧
      ∀ μ : Finset (Fin n) → ℝ, (∀ R, 0 ≤ μ R) → (∑ R, μ R) = 1 →
        (∀ J : Finset (Fin n), J.card ≤ max 1 t →
          (∑ R ∈ Finset.univ.filter (fun R => J ⊆ R), μ R) = ∏ j ∈ J, x j) →
        ∀ i : Fin n, 0 < x i → c*x i ≤
          ∑ R : Finset (Fin n), μ R*(∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => i ∈ S), σ R S)
