import AFTD.Prelude
import AFTD.Kb.NumberTheory.BinomidCoeff

/-!
# binomid_coeff_zero_left

Topic: elementary_number_theory   Node: 2cc24afa09ca

Provenance: helper lemma. folklore

For any polynomial T over the rationals and nonnegative integer j such that the product of T(k) for k from 1 to j is nonzero, the binomid coefficient D_T(0, j) equals 1.
-/

/-- The binomid coefficient D_T(0, j) equals 1 whenever the product of T(k) for 1 ≤ k ≤ j is nonzero. -/
theorem binomid_coeff_zero_left (T : Polynomial ℚ) (j : ℕ)
    (hT : ∏ k ∈ Finset.Icc 1 j, T.eval (k : ℚ) ≠ 0) :
    binomid_coeff T 0 j = 1 := by
  simp [binomid_coeff]
  exact hT
