import AFTD.Prelude
import AFTD.Kb.Tcs.QubitFiveGeneratorsDiagonalFloor

/-!
# flat_observable_four_attains

Topic: quantum   Node: cfda61e82b38

Provenance: helper lemma. The k=1 construction for OP-4066. Restricts qubit_five_generators_diagonal_floor to its four active coordinates using QFive.sphere, the four-sphere identity discussed in arXiv:2002.05010, Section 3.2.

There are five traceless Hermitian complex four by four matrices A with trace(A i times A j) equal to the Kronecker delta and with the sum of (xᴴ A i x)² over all five matrices equal to one quarter of (xᴴ x)² for every complex column x of length four.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset

theorem flat_observable_four_attains :
    ∃ A : Fin 5 → Matrix (Fin 4) (Fin 4) ℂ,
    (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
    (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
    ∀ x : Matrix (Fin 4) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (1/4:ℂ) * ((xᴴ * x) () ())^2 := by
  refine ⟨QFive.P, QFive.gp, ?_, ?_, ?_⟩
  · intro i
    simpa only [QFive.A,QFive.tr] using QFive.trA i
  · intro i j
    simpa only [QFive.A,QFive.bmul,QFive.tr] using QFive.gram i j
  intro x
  let X : QFive.V := Matrix.of fun j _ => x j ()
  have h := congrArg Complex.ofReal (QFive.sphere X 0)
  have g (j : Fin 5) : conj ((Xᴴ * QFive.P j * X) 0 0) = (Xᴴ * QFive.P j * X) 0 0 := by
    have t : (Xᴴ * QFive.P j * X)ᴴ = Xᴴ * QFive.P j * X := by simp [QFive.gp,Matrix.mul_assoc]
    exact congrFun (congrFun t 0) 0
  have col (M : Matrix (Fin 4) (Fin 4) ℂ) :
      (Xᴴ * M * X) 0 0 = (xᴴ * M * x) () () := by
    simp [Matrix.mul_apply,X,QFive.R]
  have mass : (QFive.mass X 0 : ℂ) = (xᴴ * x) () () := by
    simp [QFive.mass,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,X,
      Matrix.mul_apply,QFive.R]
  simp only [Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,g,← sq,
    Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,mass] at h
  simp only [col,QFive.K] at h
  rw [h]
  ring
