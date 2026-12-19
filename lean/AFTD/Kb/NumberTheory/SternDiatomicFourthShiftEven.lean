import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicEvenDescent
import AFTD.Kb.NumberTheory.SternDiatomicSecondShiftEven
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation

/-!
# stern_diatomic_fourth_shift_even

Topic: elementary_number_theory   Node: 1685a39c15a2

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Nonvanishing for the full even-order range at shift four.

For every natural m, including m=0, the determinant of the (2m) by (2m) matrix over the rationals with entries s(i+j+4) is nonzero. Rows and columns start at zero and s is the diatomic sequence.
-/

theorem stern_diatomic_fourth_shift_even (m : ℕ) :
    (show Matrix (Fin (2*m)) (Fin (2*m)) ℚ from
      fun i j => (sternDiatomic (i.val + j.val + 4) : ℚ)).det ≠ 0 := by
  change (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 4 (2*m)).det ≠ 0
  intro hz
  by_cases hm : m=0
  · subst m; simp at hz
  by_cases hm1 : m=1
  · subst m
    obtain ⟨_,_,_,_,e4,e5,e6,_⟩ := DiatomicBlocks.small
    rw [show 2*1=2 by rfl] at hz
    norm_num [Matrix.det_fin_two,LUMoment.hankel,e4,e5,e6] at hz
  rcases stern_diatomic_even_descent 1 m hz with ht|⟨h₁,h₂⟩
  · by_cases ha : m % 4 = 0 ∨ m % 4 = 3
    · exact stern_diatomic_filtered_binary_windows 0 ((m+1)/4) 1 m (by omega)
        (by decide) (by simp; omega) ht
    · exact stern_diatomic_hankel_binary_windows 1 ((m+2)/4) 4 (2*m) (by omega)
        (by decide) (by norm_num; omega) hz
  · rcases (show m=2*(m/2) ∨ m+1=2*((m+1)/2) by omega) with ha|ha
    · rw [ha] at h₁
      exact stern_diatomic_second_shift_even _ h₁
    · rw [ha] at h₂
      exact stern_diatomic_second_shift_even _ h₂
