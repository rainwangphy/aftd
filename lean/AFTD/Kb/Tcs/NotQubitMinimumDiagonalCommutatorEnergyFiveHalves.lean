import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitMixedFiveGeneratorsDiagonalFloor

/-!
# not_qubit_minimum_diagonal_commutator_energy_five_halves

Topic: quantum   Node: 36a473bd41a5

Provenance: original. Related work: OP-3544, IN-2261 and the compression loss of arXiv:2612.14414, equation (3). The predicted best constant uses all five normalized anticommuting matrices on four of six levels in experiment 67164. Also tested in 67177 and 67180.

The following universal claim is false. For every n≥4 and every family A of n−1 trace-orthonormal traceless Hermitian complex n by n matrices, suppose that the standard basis globally minimizes the summed squared moduli D of all diagonal entries over simultaneous unitary changes of basis. Then the sum over all ordered pairs i,j of the squared Frobenius norms of A_i A_j−A_j A_i is at least 5nD.
-/

theorem not_qubit_minimum_diagonal_commutator_energy_five_halves :
    ¬ (∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    5 * (n:ℝ) * QFlat.diagMass A ≤ (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re)) := by
  intro h
  obtain ⟨A,ha,ht,hg,hl,hc⟩ := qubit_mixed_five_generators_diagonal_floor
  have cont : Continuous (fun U => QFlat.diagMass (QFlat.changeBasis A U)) := by
    unfold QFlat.diagMass QFlat.changeBasis
    fun_prop
  obtain ⟨U,hU,hm⟩ := (QFlat.compact 56).exists_isMinOn ⟨1,by simp⟩ cont.continuousOn
  change U.conjTranspose * U = 1 at hU
  have hu : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  let F := QFlat.changeBasis A U
  have ft : ∀ i, (F i).trace = 0 := by
    intro i
    unfold F QFlat.changeBasis
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,ht i]
  have mn : ∀ V : Matrix (Fin 56) (Fin 56) ℂ, V.conjTranspose * V = 1 →
      QFlat.diagMass F ≤ QFlat.diagMass (QFlat.changeBasis F V) := by
    intro V hV
    have hUV : (U*V).conjTranspose*(U*V) = 1 := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,hV]
    have e : QFlat.changeBasis F V = QFlat.changeBasis A (U * V) := by
      funext i
      simp only [F,QFlat.changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [e]
    exact hm hUV
  have g := h 56 (by decide) F (QFlat.changeH ha U) ft (QFlat.changeG hg U hU) mn
  have t : (∑ i, ∑ j, QMix.cost (F i) (F j)) = 200+20/81 := by
    simp only [F,QFlat.changeBasis,QMix.invariant _ _ _ hU]
    exact hc
  change 5 * ((56:ℕ):ℝ) * QFlat.diagMass F ≤ ∑ i, ∑ j, QMix.cost (F i) (F j) at g
  rw [t] at g
  norm_num at g
  have u : 40+4/17 ≤ 56 * QFlat.diagMass F := hl U hU
  linarith only [g,u]
