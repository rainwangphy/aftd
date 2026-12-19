import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicBeforeException
import AFTD.Kb.NumberTheory.SternDiatomicAfterException
import AFTD.Kb.NumberTheory.SternDiatomicDyadicExceptionalZero

/-!
# stern_diatomic_dyadic_isolated_zero

Topic: elementary_number_theory   Node: 96fdfc44e455

Provenance: original. Related work: arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). The exceptional order and both of its neighbors.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. For every h=2^a the determinant H(h,3h+1) vanishes and both its neighbors are nonzero. More precisely H(h,3h)²=4^(3h−2) and H(h,3h+2)=−16 H(h,3h).
-/

theorem stern_diatomic_dyadic_isolated_zero (a : ℕ) :
    let h := 2^a
    let H := fun n => (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) h n).det
    H (3*h+1) = 0 ∧ H (3*h)^2 = 4^(3*h-2) ∧ H (3*h+2) = -16 * H (3*h) ∧
      H (3*h) ≠ 0 ∧ H (3*h+2) ≠ 0 := by
  dsimp only
  have hb := stern_diatomic_before_exception a
  have ha := stern_diatomic_after_exception a
  have hne : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3*2^a)).det ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : (2:ℕ) ≠ 0)] at hb
    exact (by positivity : (0:ℚ) < 4^(3*2^a-2)).ne hb
  exact ⟨stern_diatomic_dyadic_exceptional_zero a,hb,ha,hne,
    by rw [ha]; exact mul_ne_zero (by norm_num) hne⟩
