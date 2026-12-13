import AFTD.Prelude

/-!
# RandomizedSecretaryRule

Topic: online_algorithms   Node: 32a79b12ad56

Provenance: formalization of a published result. Source: arXiv:2612.14669

A randomized online stopping rule for n candidates specified by a conditional stopping probability in [0, 1] for each observed history prefix of candidate-value pairs.
-/

/-- A randomized online stopping rule for n candidates given by stopping probabilities conditional on observed history. -/
structure RandomizedSecretaryRule (n : ℕ) where
  stop_prob : List (Fin n × ℝ) → ℝ
  stop_prob_nonneg : ∀ l, 0 ≤ stop_prob l
  stop_prob_le_one : ∀ l, stop_prob l ≤ 1
