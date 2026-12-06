import AFTD.Prelude

/-!
# qrac_conditional_state_even

Topic: quantum   Node: a8d2f416e50d

Provenance: formalization of a published result. Source: arXiv:2612.05055 Corollary 5

Given natural numbers n and d, and a family of d × d complex matrices ρ indexed by Boolean strings x : Fin n → Bool, qrac_conditional_state_even n d ρ is the d × d complex matrix (1 / (2^(n - 1) : ℂ)) • ∑ x, ρ x, where the sum ranges over all x : Fin n → Bool with even Hamming weight (cardinality of {i : Fin n | x i = true} is even).
-/

open scoped BigOperators in
/-- The average state conditioned on the input string having even parity. -/
noncomputable def qrac_conditional_state_even (n d : ℕ)
    (ρ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ := (1 / (2 ^ (n - 1) : ℂ)) •
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => x i)).card % 2 = 0), ρ x
