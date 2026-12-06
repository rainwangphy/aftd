import AFTD.Prelude

/-!
# qrac_average_bias

Topic: quantum   Node: 2475b7e3b8eb

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (4)

The average decoding bias of a fixed QRAC strategy (ρ, O) over uniform inputs x ∈ {0,1}^n and bit positions i ∈ {1,...,n}.
-/

open scoped BigOperators in
/-- The average decoding bias of a fixed QRAC strategy over uniformly chosen inputs and bit positions. -/
noncomputable def qrac_average_bias (n d : ℕ)
    (ρ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ)
    (O : Fin n → Matrix (Fin d) (Fin d) ℂ) : ℝ := (1 / (n * 2^n : ℝ)) * ∑ i : Fin n, ∑ x : Fin n → Bool,
    (if x i then (-1 : ℝ) else 1) * ((ρ x * O i).trace).re
