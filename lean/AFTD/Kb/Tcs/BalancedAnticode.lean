import AFTD.Prelude

/-!
# balanced_anticode

Topic: combinatorics   Node: 3518a8b6f334

Provenance: formalization of a published result. Source: arXiv:2612.20231 Section 2, equation (1)

The balanced anticode T^n_2 = Delta^n_2 - Delta^n_1 in Z^n is the set of vectors v in Z^n such that the sum of the positive parts max(v_i, 0) is at most 2 and the sum of the negative parts max(-v_i, 0) is at most 1.
-/

open BigOperators in
/-- The balanced anticode Δ^n_2 - Δ^n_1 in ℤ^n: vectors whose positive parts sum to at most 2 and negative parts sum to at most 1. -/
def balanced_anticode (n : ℕ) : Set (Fin n → ℤ) :=
  {v | (∑ i, max (v i) 0 ≤ 2) ∧ (∑ i, max (-v i) 0 ≤ 1)}
