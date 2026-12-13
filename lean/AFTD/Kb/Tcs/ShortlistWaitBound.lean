import AFTD.Prelude

/-!
# shortlist_wait_bound

Topic: online_algorithms   Node: c2d75f674098

Provenance: formalization of a published result. Source: arXiv:2612.14669

For a positive integer list size ℓ, the forced-wait bound W_ℓ is defined as (1 + exp(-2))/4 + ∫_{1/e}^1 (1 + log t)(1 - t)t^ℓ dt.
-/

/-- The forced-wait bound W_ℓ for shortlist size ℓ in the secretary problem with predictions. -/
noncomputable def shortlist_wait_bound (ℓ : ℕ) : ℝ :=
  (1 + Real.exp (-2)) / 4 + ∫ t in (Real.exp (-1))..1, (1 + Real.log t) * (1 - t) * t ^ ℓ
