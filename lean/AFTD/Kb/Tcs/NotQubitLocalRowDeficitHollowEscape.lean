import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitRowDispersion
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitTwoClassRowDeficitWitness

/-!
# not_qubit_local_row_deficit_hollow_escape

Topic: quantum   Node: 06e4a8e17981

Provenance: helper lemma. OP-3544. Compression loss in arXiv:2612.14414, equation (3). IN-2217. Follow-up to qubit_minimum_diagonal_hollow_support. Numerical experiments 66810, 66811 and 66813, using the local obstruction from 65844.

The following universal assertion fails. For n≥4 suppose n−1 trace-orthonormal traceless Hermitian matrices have a local minimum of squared diagonal mass D at the standard basis, and twice the row dispersion is strictly below n²D. After erasing the diagonals, there exists a simultaneous zero-diagonal basis in which some column mixes two coordinates with distinct original diagonal values.
-/

theorem not_qubit_local_row_deficit_hollow_escape :
    ¬ (∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∃ ε : ℝ, 0 < ε ∧ ∀ U : Matrix (Fin n) (Fin n) ℂ,
      U.conjTranspose * U = 1 → (∑ i, ∑ j, Complex.normSq ((U - 1) i j)) < ε →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    2 * qubit_row_dispersion A < (n:ℝ)^2 * QFlat.diagMass A →
    ∃ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 ∧
      (∀ a i, (U.conjTranspose * Matrix.of (QFlat.off (A a)) * U) i i = 0) ∧
      ∃ (a : Fin (n-1)) (i j l : Fin n), U i l ≠ 0 ∧ U j l ≠ 0 ∧ A a i i ≠ A a j j) := by
  intro h
  obtain ⟨n,hn⟩ : ∃ n : ℕ, n=131072 := ⟨_,rfl⟩
  obtain ⟨m,hm⟩ : ∃ m : ℕ, m=16384 := ⟨_,rfl⟩
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨X,hx,ht,hg,hm,hd,hs⟩ :=
    qubit_two_class_row_deficit_witness (G:=ZMod m) ((ZMod.card m).trans hm) hn
  obtain ⟨U,_,hU,t,i,j,l,hi,hj,hne⟩ := h n (by omega) X hx ht hg hm hd
  exact hne (hs U hU t i j l hi hj)
