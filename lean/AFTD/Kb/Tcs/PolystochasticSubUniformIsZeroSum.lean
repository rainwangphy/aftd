import AFTD.Prelude
import AFTD.Kb.Tcs.IsPolystochastic
import AFTD.Kb.Tcs.UniformMultidimMatrix
import AFTD.Kb.Tcs.IsZeroSumMultidimMatrix

/-!
# polystochastic_sub_uniform_is_zero_sum

Topic: combinatorics   Node: 066ab613c8d2

Provenance: helper lemma. arXiv:2612.38702, Proposition 1 proof

For any d-dimensional polystochastic matrix A of order n ≥ 1, the matrix A - J_n^d is a zero-sum matrix, where J_n^d is the uniform matrix with all entries 1/n.
-/

/-- Subtracting the uniform matrix from a polystochastic matrix yields a zero-sum matrix. -/
theorem polystochastic_sub_uniform_is_zero_sum {d n : ℕ} (hn : 0 < n)
    (A : (Fin d → Fin n) → ℝ) (hA : is_polystochastic A) :
    is_zero_sum_multidim_matrix (A - uniform_multidim_matrix d n) := by
  intro k α
  simp only [Pi.sub_apply, uniform_multidim_matrix, Finset.sum_sub_distrib]
  have h1 : ∑ x : Fin n, A (Function.update α k x) = 1 := hA.2 k α
  rw [h1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hn)
  rw [mul_one_div_cancel hn_ne, sub_self]
