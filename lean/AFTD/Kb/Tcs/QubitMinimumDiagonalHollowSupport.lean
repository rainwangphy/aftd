import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.G

/-!
# qubit_minimum_diagonal_hollow_support

Topic: quantum   Node: 21d52adbb841

Provenance: helper lemma. OP-3544, motivated by arXiv:2612.14414, equation (3), and the reduction via qubit_minimum_diagonal_row_dispersion. IN-2217, experiments 66810–11.

Let the current basis globally minimize the sum of squared moduli of the diagonal entries of a family of n−1 complex matrices. Erase the diagonals. In any unitary basis giving all the erased matrices zero diagonals, any two rows that occur together in a column have identical original diagonal values for each matrix.
-/

namespace QMix
open Matrix Complex Finset QFlat
open scoped ComplexConjugate
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℂ

lemma total (X : Sq) : (((QFlat.wt X + ∑ j, normSq (X j j)):ℝ):ℂ) = (Xᴴ*X).trace := by
  have q : QFlat.wt X + ∑ j, normSq (X j j) = ∑ i, ∑ j, normSq (X i j) := by
    unfold QFlat.wt
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e (j) : normSq (QFlat.off X i j) = normSq (X i j) - if j=i then normSq (X i i) else 0 := by
      by_cases ij : i=j
      · subst j; simp [QFlat.off]
      · simp [QFlat.off,ij,Ne.symm ij]
    simp [e,sum_sub_distrib]
  rw [q,sum_comm]
  simp only [ofReal_sum,normSq_eq_conj_mul_self,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def]

lemma erase (X U : Sq) (hu : Uᴴ*U=1) :
    QFlat.wt (Uᴴ * diagonal X.diag * U) + ∑ j, normSq ((Uᴴ * diagonal X.diag * U) j j) =
      ∑ j, normSq (X j j) := by
  apply ofReal_injective
  rw [total]
  have hu' : U*Uᴴ=1 := mul_eq_one_comm.mp hu
  let Z := diagonal X.diag
  have e : (Uᴴ * Z * U)ᴴ * (Uᴴ * Z * U) = Uᴴ * (Zᴴ * Z) * U := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    calc
      _ = Uᴴ * Zᴴ * (U * Uᴴ) * Z * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu',Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace_mul_cycle,hu',Matrix.one_mul, ← total]
  have z : QFlat.wt Z = 0 := by
    have g (i j) : QFlat.off Z i j = 0 := by
      by_cases ij : i=j <;> simp [QFlat.off,Z,ij]
    unfold QFlat.wt
    simp [g]
  rw [z,zero_add]
  simp [Z]

end
end QMix

theorem qubit_minimum_diagonal_hollow_support {n : ℕ}
    (A : Fin (n-1) → Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U))
    (U : Matrix (Fin n) (Fin n) ℂ) (hu : U.conjTranspose * U = 1)
    (h : ∀ a i, (U.conjTranspose * Matrix.of (QFlat.off (A a)) * U) i i = 0)
    (a : Fin (n-1)) (i j l : Fin n) (hi : U i l ≠ 0) (hj : U j l ≠ 0) :
    A a i i = A a j j := by
  let P := fun b => Matrix.diagonal (A b).diag
  let Y := QFlat.changeBasis P U
  have diag (b l) : QFlat.changeBasis A U b l l = Y b l l := by
    have e : A b = P b + Matrix.of (QFlat.off (A b)) := by
      ext i j
      by_cases ij : i=j <;> simp [P,QFlat.off,Matrix.diagonal_apply,ij]
    change (U.conjTranspose * A b * U) l l = (U.conjTranspose * P b * U) l l
    rw [e,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply,h,add_zero]
  have t : QFlat.mass Y + QFlat.diagMass Y = QFlat.diagMass A := by
    unfold QFlat.mass QFlat.diagMass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => QMix.erase (A b) U hu
  have p := hm U hu
  unfold QFlat.diagMass at p
  simp_rw [diag] at p
  change QFlat.diagMass A ≤ QFlat.diagMass Y at p
  have z : QFlat.mass Y = 0 := by
    refine le_antisymm (by linarith) ?_
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have eq : P a * U = U * Y a := by
    have m : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hu
    change _ = U * (U.conjTranspose * P a * U)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,m,Matrix.one_mul]
  have col (b : Fin n) (hb : U b l ≠ 0) : A a b b = Y a l l := by
    have e := congrArg (fun X => X b l) eq
    change (P a * U) b l = (U * Y a) b l at e
    rw [Matrix.mul_apply,Matrix.mul_apply] at e
    rw [Finset.sum_eq_single b,Finset.sum_eq_single l] at e
    · simp only [P,Matrix.diagonal_apply_eq,Matrix.diag_apply] at e
      rw [mul_comm] at e
      exact mul_left_cancel₀ hb e
    · intro k _ hk
      rw [QFlat.mass_zero z a k l hk,mul_zero]
    · simp
    · intro k _ hk
      simp [P,Ne.symm hk]
    · simp
  exact (col i hi).trans (col j hj).symm
