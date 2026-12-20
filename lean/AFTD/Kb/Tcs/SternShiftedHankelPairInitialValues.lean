import AFTD.Prelude
import AFTD.Kb.Tcs.SternShiftedHankelX
import AFTD.Kb.Tcs.SternShiftedHankelY
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.SternShiftedHankel
import AFTD.Kb.NumberTheory.SternDiatomic

/-!
# stern_shifted_hankel_pair_initial_values

Topic: combinatorics   Node: 57764431d713

Provenance: helper lemma. arXiv:2612.26228 §5.1

The initial pair of normalized shifted Hankel determinants at k = 1 is (X_1, Y_1) = (0, 2).
-/

/-- Initial values (X_1, Y_1) = (0, 2). -/
theorem stern_shifted_hankel_pair_initial_values :
    sternShiftedHankelX 1 = 0 ∧ sternShiftedHankelY 1 = 2 := by
  have hM4 : (LUMoment.hankel (fun j => (sternDiatomic j : ℤ)) 1 4) =
      (Matrix.of ![![(1 : ℤ), 1, 2, 1],
                   ![1, 2, 1, 3],
                   ![2, 1, 3, 2],
                   ![1, 3, 2, 3]] : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LUMoment.hankel] <;>
      repeat (unfold sternDiatomic; norm_num)
  have hM5 : (LUMoment.hankel (fun j => (sternDiatomic j : ℤ)) 1 5) =
      (Matrix.of ![![(1 : ℤ), 1, 2, 1, 3],
                   ![1, 2, 1, 3, 2],
                   ![2, 1, 3, 2, 3],
                   ![1, 3, 2, 3, 1],
                   ![3, 2, 3, 1, 4]] : Matrix (Fin 5) (Fin 5) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LUMoment.hankel] <;>
      repeat (unfold sternDiatomic; norm_num)
  unfold sternShiftedHankelX sternShiftedHankelY sternShiftedHankel
  rw [hM4, hM5]
  decide
