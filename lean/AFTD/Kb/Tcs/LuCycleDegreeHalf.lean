import AFTD.Prelude
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# lu_cycle_degree_half

Topic: graphs   Node: 6eb7ee4c9b44

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Fourier cancellation for the coefficients of the trace of a cyclic transfer. Experiment 65011.

For a list of edge weights the degree of the cyclic independent-set polynomial LUPhase.cycle is at most half the length rounded down. Conjugate by the matrix S with rows (1,0),(1,1). Then S * edge a = !![1,X*C a;1,0] * S. For the product of these latter matrices in list order and length n≥1 bound twice the natural degree at entry (i,j) by n+j−i, base n=1 directly, then use the recurrence at a new first letter. Use the two diagonal entries and invariance of trace.
-/

open Matrix

noncomputable def lu_cycle_degree_half_S_mat {F : Type} [Field F] :
    Matrix (Fin 2) (Fin 2) (Polynomial F) :=
  !![1, 0; 1, 1]

noncomputable def lu_cycle_degree_half_S_inv {F : Type} [Field F] :
    Matrix (Fin 2) (Fin 2) (Polynomial F) :=
  !![1, 0; -1, 1]

noncomputable def lu_cycle_degree_half_T {F : Type} [Field F] (a : F) :
    Matrix (Fin 2) (Fin 2) (Polynomial F) :=
  !![1, Polynomial.X * Polynomial.C a; 1, 0]

noncomputable def lu_cycle_degree_half_prodT {F : Type} [Field F] :
    List F → Matrix (Fin 2) (Fin 2) (Polynomial F)
  | [] => 1
  | a :: w => lu_cycle_degree_half_T a * lu_cycle_degree_half_prodT w

theorem lu_cycle_degree_half_S_mul_edge {F : Type} [Field F] (a : F) :
    lu_cycle_degree_half_S_mat * LUPhase.edge a = lu_cycle_degree_half_T a * lu_cycle_degree_half_S_mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lu_cycle_degree_half_S_mat, LUPhase.edge, lu_cycle_degree_half_T, mul_apply, Fin.sum_univ_two, mul_add]

theorem lu_cycle_degree_half_S_mul_block {F : Type} [Field F] (w : List F) :
    lu_cycle_degree_half_S_mat * LUPhase.block w = lu_cycle_degree_half_prodT w * lu_cycle_degree_half_S_mat := by
  induction w with
  | nil => simp [lu_cycle_degree_half_prodT, LUPhase.block]
  | cons a w ih =>
    have hblock : LUPhase.block (a :: w) = LUPhase.edge a * LUPhase.block w := rfl
    have hprodT : lu_cycle_degree_half_prodT (a :: w) = lu_cycle_degree_half_T a * lu_cycle_degree_half_prodT w := rfl
    rw [hblock, hprodT]
    calc lu_cycle_degree_half_S_mat * (LUPhase.edge a * LUPhase.block w)
      _ = (lu_cycle_degree_half_S_mat * LUPhase.edge a) * LUPhase.block w := by rw [mul_assoc]
      _ = (lu_cycle_degree_half_T a * lu_cycle_degree_half_S_mat) * LUPhase.block w := by rw [lu_cycle_degree_half_S_mul_edge]
      _ = lu_cycle_degree_half_T a * (lu_cycle_degree_half_S_mat * LUPhase.block w) := by rw [← mul_assoc]
      _ = lu_cycle_degree_half_T a * (lu_cycle_degree_half_prodT w * lu_cycle_degree_half_S_mat) := by rw [ih]
      _ = (lu_cycle_degree_half_T a * lu_cycle_degree_half_prodT w) * lu_cycle_degree_half_S_mat := by rw [mul_assoc]

theorem lu_cycle_degree_half_trace_block_eq_trace_prodT {F : Type} [Field F] (w : List F) :
    (LUPhase.block w).trace = (lu_cycle_degree_half_prodT w).trace := by
  have hS_inv : (lu_cycle_degree_half_S_mat : Matrix (Fin 2) (Fin 2) (Polynomial F)) * lu_cycle_degree_half_S_inv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lu_cycle_degree_half_S_mat, lu_cycle_degree_half_S_inv, mul_apply, Fin.sum_univ_two, one_apply]
  have hinv_S : (lu_cycle_degree_half_S_inv : Matrix (Fin 2) (Fin 2) (Polynomial F)) * lu_cycle_degree_half_S_mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [lu_cycle_degree_half_S_mat, lu_cycle_degree_half_S_inv, mul_apply, Fin.sum_univ_two, one_apply]
  have hM : lu_cycle_degree_half_prodT w = lu_cycle_degree_half_S_mat * LUPhase.block w * lu_cycle_degree_half_S_inv := by
    calc lu_cycle_degree_half_prodT w = lu_cycle_degree_half_prodT w * 1 := by rw [mul_one]
    _ = lu_cycle_degree_half_prodT w * (lu_cycle_degree_half_S_mat * lu_cycle_degree_half_S_inv) := by rw [hS_inv]
    _ = (lu_cycle_degree_half_prodT w * lu_cycle_degree_half_S_mat) * lu_cycle_degree_half_S_inv := by rw [mul_assoc]
    _ = (lu_cycle_degree_half_S_mat * LUPhase.block w) * lu_cycle_degree_half_S_inv := by rw [lu_cycle_degree_half_S_mul_block]
    _ = lu_cycle_degree_half_S_mat * LUPhase.block w * lu_cycle_degree_half_S_inv := rfl
  rw [hM]
  rw [Matrix.trace_mul_comm (lu_cycle_degree_half_S_mat * LUPhase.block w) lu_cycle_degree_half_S_inv]
  rw [← mul_assoc, hinv_S, one_mul]

theorem lu_cycle_degree_half_trace_two {R : Type} [AddCommMonoid R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.trace = M 0 0 + M 1 1 := by
  simp [trace, Fin.sum_univ_two]

theorem lu_cycle_degree_half_natDegree_C_mul_X_le {F : Type} [Field F] (a : F) :
    (Polynomial.C a * Polynomial.X : Polynomial F).natDegree ≤ 1 := by
  calc (Polynomial.C a * Polynomial.X : Polynomial F).natDegree
    _ ≤ (Polynomial.C a).natDegree + Polynomial.X.natDegree := Polynomial.natDegree_mul_le
    _ = 0 + 1 := by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
    _ = 1 := by rfl

theorem lu_cycle_degree_half_prodT_singleton {F : Type} [Field F] (a : F) :
    lu_cycle_degree_half_prodT [a] = lu_cycle_degree_half_T a := by
  change lu_cycle_degree_half_T a * 1 = lu_cycle_degree_half_T a
  rw [mul_one]

theorem lu_cycle_degree_half_prodT_singleton_entry {F : Type} [Field F] (a : F) (i j : Fin 2) :
    2 * (lu_cycle_degree_half_prodT [a] i j).natDegree + i.val ≤ [a].length + j.val := by
  rw [lu_cycle_degree_half_prodT_singleton]
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  have hj : j = 0 ∨ j = 1 := by fin_cases j <;> decide
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · simp [lu_cycle_degree_half_T, Polynomial.natDegree_one]
  · simp [lu_cycle_degree_half_T]
    have h := lu_cycle_degree_half_natDegree_C_mul_X_le a
    linarith
  · simp [lu_cycle_degree_half_T, Polynomial.natDegree_one]
  · simp [lu_cycle_degree_half_T, Polynomial.natDegree_zero]

theorem lu_cycle_degree_half_prodT_cons_entry_zero {F : Type} [Field F] (a : F) (w : List F) (j : Fin 2) :
    lu_cycle_degree_half_prodT (a :: w) 0 j =
      lu_cycle_degree_half_prodT w 0 j + (Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j := by
  change (lu_cycle_degree_half_T a * lu_cycle_degree_half_prodT w) 0 j = _
  simp [mul_apply, Fin.sum_univ_two, lu_cycle_degree_half_T, mul_comm (Polynomial.X : Polynomial F)]

theorem lu_cycle_degree_half_prodT_cons_entry_one {F : Type} [Field F] (a : F) (w : List F) (j : Fin 2) :
    lu_cycle_degree_half_prodT (a :: w) 1 j = lu_cycle_degree_half_prodT w 0 j := by
  change (lu_cycle_degree_half_T a * lu_cycle_degree_half_prodT w) 1 j = _
  simp [mul_apply, Fin.sum_univ_two, lu_cycle_degree_half_T]

theorem lu_cycle_degree_half_prodT_step {F : Type} [Field F] (a : F) (w : List F)
    (ih : ∀ i j : Fin 2, 2 * (lu_cycle_degree_half_prodT w i j).natDegree + i.val ≤ w.length + j.val)
    (i j : Fin 2) :
    2 * (lu_cycle_degree_half_prodT (a :: w) i j).natDegree + i.val ≤ (a :: w).length + j.val := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi with rfl | rfl
  · -- i = 0
    rw [lu_cycle_degree_half_prodT_cons_entry_zero]
    change 2 * (lu_cycle_degree_half_prodT w 0 j + (Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j).natDegree + 0 ≤
      (w.length + 1) + j.val
    rw [add_zero]
    have hsum := Polynomial.natDegree_add_le (lu_cycle_degree_half_prodT w 0 j) ((Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j)
    have hmul : ((Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j).natDegree ≤
        1 + (lu_cycle_degree_half_prodT w 1 j).natDegree := by
      calc ((Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j).natDegree
        _ ≤ (Polynomial.C a * Polynomial.X).natDegree + (lu_cycle_degree_half_prodT w 1 j).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 1 + (lu_cycle_degree_half_prodT w 1 j).natDegree :=
          Nat.add_le_add_right (lu_cycle_degree_half_natDegree_C_mul_X_le a) _
    have h1 : 2 * (lu_cycle_degree_half_prodT w 0 j).natDegree ≤ w.length + 1 + j.val := by
      have := ih 0 j
      linarith
    have h2 : 2 * ((Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j).natDegree ≤ w.length + 1 + j.val := by
      have := ih 1 j
      have : (1 : Fin 2).val = 1 := rfl
      linarith
    have hmax : 2 * max (lu_cycle_degree_half_prodT w 0 j).natDegree
        ((Polynomial.C a * Polynomial.X) * lu_cycle_degree_half_prodT w 1 j).natDegree ≤ w.length + 1 + j.val := by
      rw [mul_max_of_nonneg _ _ (by decide : (0:ℕ) ≤ 2)]
      exact max_le h1 h2
    exact le_trans (Nat.mul_le_mul_left 2 hsum) hmax
  · -- i = 1
    rw [lu_cycle_degree_half_prodT_cons_entry_one]
    change 2 * (lu_cycle_degree_half_prodT w 0 j).natDegree + 1 ≤ (w.length + 1) + j.val
    have := ih 0 j
    linarith

theorem lu_cycle_degree_half_prodT_entry_deg {F : Type} [Field F] (w : List F) (hw : w ≠ []) (i j : Fin 2) :
    2 * (lu_cycle_degree_half_prodT w i j).natDegree + i.val ≤ w.length + j.val := by
  revert hw i j
  induction w with
  | nil => intro hw; contradiction
  | cons a w ih =>
    intro _ i j
    cases w with
    | nil => exact lu_cycle_degree_half_prodT_singleton_entry a i j
    | cons b w' =>
      apply lu_cycle_degree_half_prodT_step a (b :: w') (ih (by simp)) i j

open LUPhase Polynomial in
theorem lu_cycle_degree_half {F : Type} [Field F] (w : List F) :
    (cycle w).natDegree ≤ w.length/2 := by
  cases w with
  | nil =>
    have : (cycle ([] : List F)) = 2 := by
      simp [cycle, block, Matrix.trace]
    rw [this]
    have h2 : (2 : Polynomial F) = Polynomial.C 2 := (_root_.map_ofNat Polynomial.C 2).symm
    rw [h2, Polynomial.natDegree_C]
    exact Nat.zero_le _
  | cons a w' =>
    have hw : (a :: w') ≠ [] := by simp
    have htrace : (cycle (a :: w')) =
        lu_cycle_degree_half_prodT (a :: w') 0 0 + lu_cycle_degree_half_prodT (a :: w') 1 1 := by
      have : cycle (a :: w') = (block (a :: w')).trace := rfl
      rw [this, lu_cycle_degree_half_trace_block_eq_trace_prodT, lu_cycle_degree_half_trace_two]
    have hsum := Polynomial.natDegree_add_le (lu_cycle_degree_half_prodT (a :: w') 0 0) (lu_cycle_degree_half_prodT (a :: w') 1 1)
    have h00 : 2 * (lu_cycle_degree_half_prodT (a :: w') 0 0).natDegree ≤ (a :: w').length := by
      have := lu_cycle_degree_half_prodT_entry_deg (a :: w') hw 0 0
      linarith
    have h11 : 2 * (lu_cycle_degree_half_prodT (a :: w') 1 1).natDegree ≤ (a :: w').length := by
      have := lu_cycle_degree_half_prodT_entry_deg (a :: w') hw 1 1
      have : (1 : Fin 2).val = 1 := rfl
      linarith
    have hmax : 2 * max (lu_cycle_degree_half_prodT (a :: w') 0 0).natDegree
        (lu_cycle_degree_half_prodT (a :: w') 1 1).natDegree ≤ (a :: w').length := by
      rw [mul_max_of_nonneg _ _ (by decide : (0:ℕ) ≤ 2)]
      exact max_le h00 h11
    have h2deg : 2 * (cycle (a :: w')).natDegree ≤ (a :: w').length := by
      rw [htrace]
      exact le_trans (Nat.mul_le_mul_left 2 hsum) hmax
    omega
