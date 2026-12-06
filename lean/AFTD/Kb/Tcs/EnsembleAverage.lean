import AFTD.Prelude

/-!
# ensemble_average

Topic: quantum   Node: 49f768d1c4c4

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (52)

For a finite type d, a natural number n, and an ensemble ρ : (Fin n → Bool) → Matrix d d ℂ of d × d complex matrices indexed by Boolean functions on Fin n, ensemble_average n ρ is the d × d complex matrix (1 / (2 : ℂ) ^ n) • ∑ x : Fin n → Bool, ρ x.
-/

/-- The uniform average state S of an ensemble of 2^n quantum states. -/
noncomputable def ensemble_average {d : Type*} [Fintype d] (n : ℕ) (ρ : (Fin n → Bool) → Matrix d d ℂ) : Matrix d d ℂ := (1 / (2 : ℂ) ^ n) • ∑ x : Fin n → Bool, ρ x
