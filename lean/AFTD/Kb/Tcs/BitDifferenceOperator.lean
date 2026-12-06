import AFTD.Prelude

/-!
# bit_difference_operator

Topic: quantum   Node: 59f54910341f

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (7)

For a finite type d, a natural number n, an ensemble ρ : (Fin n → Bool) → Matrix d d ℂ of d × d complex matrices indexed by Boolean functions on Fin n, and an index i : Fin n, bit_difference_operator n ρ i is the d × d complex matrix (1 / (2 : ℂ) ^ n) • ∑ x : Fin n → Bool, (if x i then (-1 : ℂ) else 1) • ρ x.
-/

/-- The i-th bit difference operator Delta_i of a quantum state ensemble. -/
noncomputable def bit_difference_operator {d : Type*} [Fintype d] (n : ℕ) (ρ : (Fin n → Bool) → Matrix d d ℂ) (i : Fin n) : Matrix d d ℂ := (1 / (2 : ℂ) ^ n) • ∑ x : Fin n → Bool, (if x i then (-1 : ℂ) else 1) • ρ x
