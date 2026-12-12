import AFTD.Prelude

/-!
# matching_social_welfare

Topic: social_choice   Node: 11fa231959f8

Provenance: formalization of a published result. Source: arXiv:2612.16854:154

For a natural number n, a valuation profile v : Fin n → Fin n → NNReal, and a bijection M : Fin n ≃ Fin n, matching_social_welfare n v M is the sum in NNReal over all i : Fin n of v i (M i).
-/

/-- Utilitarian social welfare of a perfect matching. -/
noncomputable def matching_social_welfare (n : ℕ) (v : Fin n → Fin n → NNReal) (M : Fin n ≃ Fin n) : NNReal := ∑ i, v i (M i)
