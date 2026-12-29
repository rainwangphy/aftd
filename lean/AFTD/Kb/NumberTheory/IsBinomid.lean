import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinomidCoeff

/-!
# IsBinomid

Topic: elementary_number_theory   Node: 282db509e8ea

Provenance: formalization of a published result. Source: arXiv:2612.32680, Section 1

A polynomial T over the rationals is binomid if its binomid coefficient D_T(i, j) is an integer for all nonnegative integers i and j.
-/

/-- A polynomial T is binomid if all of its binomid coefficients D_T(i, j) are integers. -/
def IsBinomid (T : Polynomial ℚ) : Prop :=
  ∀ i j : ℕ, ∃ z : ℤ, binomid_coeff T i j = (z : ℚ)
