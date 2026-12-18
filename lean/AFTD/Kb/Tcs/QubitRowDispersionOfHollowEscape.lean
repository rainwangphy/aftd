import AFTD.Prelude
import AFTD.Kb.Tcs.QubitMinimumDiagonalHollowSupport
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound

/-!
# qubit_row_dispersion_of_hollow_escape

Topic: quantum   Node: 6b7b3c63e6fe

Provenance: helper lemma. OP-3544. Reduction of the proposed lower row inequality to the alternative basis condition in IN-2217. See experiments 66810 and 66813.

If a strict row deficit at a local minimum always gives a mixing simultaneous zero-diagonal basis for the erased family, then at a global minimum twice the row dispersion is at least n² times the squared diagonal mass.
-/

theorem qubit_row_dispersion_of_hollow_escape
    (escape : ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → (∑ i, ∑ j, Complex.normSq ((U - 1) i j)) < ε →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    2 * qubit_row_dispersion A < (n:ℝ)^2 * QFlat.diagMass A →
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 ∧
      (∀ a i, (U.conjTranspose * Matrix.of (QFlat.off (A a)) * U) i i = 0) ∧
      ∃ (a : Fin (n-1)) (i j l : Fin n), U i l ≠ 0 ∧ U j l ≠ 0 ∧ A a i i ≠ A a j j) :
    ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    (n:ℝ)^2 * QFlat.diagMass A ≤ 2 * qubit_row_dispersion A := by
  intro n hn A hHerm htrace hort hmin
  by_contra! hlt
  have hloc : ∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → (∑ i, ∑ j, Complex.normSq ((U - 1) i j)) < ε →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U) :=
    ⟨1, Real.zero_lt_one, fun U hU _ => hmin U hU⟩
  rcases escape n hn A hHerm htrace hort hloc hlt with
    ⟨U, hU, hzero, a, i, j, l, hi, hj, hneq⟩
  exact hneq (qubit_minimum_diagonal_hollow_support A hmin U hU hzero a i j l hi hj)
