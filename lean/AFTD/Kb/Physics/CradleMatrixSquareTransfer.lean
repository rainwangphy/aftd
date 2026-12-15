import AFTD.Prelude
import AFTD.Kb.Physics.CradleCauchyDifferenceBound

/-!
# cradle_matrix_square_transfer

Topic: classical_mechanics   Node: c9f02306008a

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

If the sums of absolute values along the rows and columns of a real n by d matrix B are at most three, the sum of squares of the entries of the row vector u B is at most nine times the sum of squares for u.
-/

theorem cradle_matrix_square_transfer {n d : ℕ} (B : Fin n → Fin d → ℝ)
    (row : ∀ i, ∑ j, |B i j| ≤ 3) (col : ∀ j, ∑ i, |B i j| ≤ 3)
    (u : Fin n → ℝ) :
    (∑ j, (∑ i, u i * B i j)^2) ≤ 9 * ∑ i, (u i)^2 := by
  have hcol : ∀ j : Fin d,
      (∑ i, u i * B i j) ^ 2 ≤ 3 * ∑ i, (u i) ^ 2 * |B i j| := by
    intro j
    have hcs : (∑ i, |u i| * |B i j|) ^ 2 ≤
        (∑ i, |B i j|) * (∑ i, (u i) ^ 2 * |B i j|) := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (Finset.univ : Finset (Fin n))
        (r := fun i => |u i| * |B i j|)
        (f := fun i => |B i j|)
        (g := fun i => (u i) ^ 2 * |B i j|)
      · intro i _
        exact abs_nonneg (B i j)
      · intro i _
        exact mul_nonneg (sq_nonneg (u i)) (abs_nonneg (B i j))
      · intro i _
        exact le_of_eq (by
          calc
            (|u i| * |B i j|) ^ 2 = (u i) ^ 2 * |B i j| ^ 2 := by
              rw [mul_pow, sq_abs]
            _ = |B i j| * ((u i) ^ 2 * |B i j|) := by ring)
    have h_abs : |∑ i, u i * B i j| ≤ ∑ i, |u i| * |B i j| := by
      simpa [abs_mul] using
        Finset.abs_sum_le_sum_abs (fun i => u i * B i j) (Finset.univ : Finset (Fin n))
    have hsumabs_nonneg : 0 ≤ ∑ i, |u i| * |B i j| := by
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (abs_nonneg (u i)) (abs_nonneg (B i j))
    have hsq1 : (∑ i, u i * B i j) ^ 2 ≤ (∑ i, |u i| * |B i j|) ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg hsumabs_nonneg]
      exact h_abs
    calc
      (∑ i, u i * B i j) ^ 2 ≤ (∑ i, |u i| * |B i j|) ^ 2 := hsq1
      _ ≤ (∑ i, |B i j|) * (∑ i, (u i) ^ 2 * |B i j|) := hcs
      _ ≤ 3 * ∑ i, (u i) ^ 2 * |B i j| := by
        exact mul_le_mul_of_nonneg_right (col j)
          (Finset.sum_nonneg fun i _ =>
            mul_nonneg (sq_nonneg (u i)) (abs_nonneg (B i j)))
  calc
    (∑ j, (∑ i, u i * B i j) ^ 2)
        ≤ ∑ j, 3 * ∑ i, (u i) ^ 2 * |B i j| := by
      exact Finset.sum_le_sum fun j _ => hcol j
    _ = 3 * ∑ j, ∑ i, (u i) ^ 2 * |B i j| := by
      rw [Finset.mul_sum]
    _ = 3 * ∑ i, ∑ j, (u i) ^ 2 * |B i j| := by
      rw [Finset.sum_comm]
    _ = 3 * ∑ i, (u i) ^ 2 * ∑ j, |B i j| := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
    _ ≤ 3 * ∑ i, (u i) ^ 2 * 3 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (row i) (sq_nonneg (u i))
    _ = 9 * ∑ i, (u i) ^ 2 := by
      have h : (∑ i, (u i) ^ 2 * 3) = 3 * ∑ i, (u i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h]
      ring
