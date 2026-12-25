import AFTD.Prelude

/-!
# BambooInstance

Topic: online_algorithms   Node: 76bf35d4bb09

Provenance: formalization of a published result. Source: arXiv:2612.39661

An instance of the bamboo trimming problem with n bamboos consists of fixed non-negative rational growth rates rate : Fin n → ℚ whose sum over all i : Fin n equals 1.
-/

/-- An instance of the bamboo trimming problem with n bamboos, defined by non-negative rational growth rates summing to 1. -/
structure BambooInstance (n : ℕ) where
  rate : Fin n → ℚ
  rate_nonneg : ∀ i, 0 ≤ rate i
  rate_sum : ∑ i, rate i = 1
