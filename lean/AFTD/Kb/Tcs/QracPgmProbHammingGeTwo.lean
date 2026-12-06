import AFTD.Prelude

/-!
# qrac_pgm_prob_hamming_ge_two

Topic: quantum   Node: c3784eafb04f

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eqs. (56), (74), (83)

Given natural numbers n and d, a family of d × d complex matrices ρ indexed by Boolean strings x : Fin n → Bool, and a d × d complex matrix R, qrac_pgm_prob_hamming_ge_two n d ρ R is the real number (1 / (2^n : ℝ)^2) * ∑ x : Fin n → Bool, ∑ z : Fin n → Bool, if 2 ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card then ((ρ x * R * ρ z * R).trace).re else 0.
-/

open scoped BigOperators in
/-- The probability Pr(H ≥ 2) that the full PGM decoding output has Hamming distance at least 2 from the input. -/
noncomputable def qrac_pgm_prob_hamming_ge_two (n d : ℕ)
    (ρ : (Fin n → Bool) → Matrix (Fin d) (Fin d) ℂ)
    (R : Matrix (Fin d) (Fin d) ℂ) : ℝ := (1 / ((2 ^ n : ℝ) ^ 2)) *
    ∑ x : Fin n → Bool, ∑ z : Fin n → Bool,
      if 2 ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ z i)).card then
        ((ρ x * R * ρ z * R).trace).re
      else 0
