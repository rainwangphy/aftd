import AFTD.Prelude

/-!
# qrac_average_state

Topic: quantum   Node: 75af67f84980

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (52)

Given natural numbers n and d, and a family of d × d complex matrices ρ indexed by Boolean strings x : Fin n → Bool, qrac_average_state n d ρ is the d × d complex matrix (1 / (2^n : ℂ)) • ∑ x : Fin n → Bool, ρ x, the uniform average of the matrices ρ x over all 2^n Boolean strings.
-/

open scoped BigOperators in
/-- The uniform average state S = (1/2^n) ∑_x ρ_x of a QRAC encoding. -/
noncomputable def qrac_average_state (n d : ℕ)
    (ρ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := (1 / (2 ^ n : ℂ)) • ∑ x : Fin n → Bool, ρ x
