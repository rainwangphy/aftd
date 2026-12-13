import AFTD.Prelude

/-!
# ShortlistAdvice

Topic: online_algorithms   Node: 497e3f7699d0

Provenance: formalization of a published result. Source: arXiv:2612.14669

For natural numbers n and ℓ, ShortlistAdvice n ℓ is the structure of advice for n candidates with a shortlist of size ℓ, consisting of a distinguished candidate index distinguished : Fin n, a shortlist : Finset (Fin n) of size card_shortlist : shortlist.card = ℓ not containing the distinguished candidate (not_mem : distinguished ∉ shortlist), and real predicted values pred_max and pred_runner_up satisfying pred_pos : 0 < pred_runner_up and pred_lt : pred_runner_up < pred_max.
-/

/-- Advice for a secretary rule consisting of candidate indices in Fin n, a shortlist of ℓ runner-up candidates, and predicted values. -/
structure ShortlistAdvice (n ℓ : ℕ) where
  distinguished : Fin n
  shortlist : Finset (Fin n)
  card_shortlist : shortlist.card = ℓ
  not_mem : distinguished ∉ shortlist
  pred_max : ℝ
  pred_runner_up : ℝ
  pred_pos : 0 < pred_runner_up
  pred_lt : pred_runner_up < pred_max
