import AFTD.Prelude

/-!
# prior_aware_poisson_losses

Topic: online_algorithms   Node: 684369fa2327

Provenance: helper lemma. step towards offline_contention_value_of_prior_mod_four_trichotomy

The set of unmarked expected Poisson shortfall losses (N - k)^+ / k across finite distributions matching the first t Poisson moments of parameter k.
-/

/-- The set of unmarked expected Poisson shortfall losses (N - k)^+ / k across finite distributions matching the first t Poisson moments of parameter k. -/
def prior_aware_poisson_losses (t k : ℕ) : Set ℝ := {v | ∃ (n : ℕ) (a : Fin n → ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) ∧
    (∀ j : Fin t, (∑ i, w i * ((a i).choose j.val : ℝ)) = (k : ℝ)^j.val / j.val.factorial) ∧
    v = (1 / (k : ℝ)) * ∑ i, w i * max 0 ((a i : ℝ) - k)}
