import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossOfRowDispersionBounds
import AFTD.Kb.Tcs.QubitCompressionLossCommutingFamilyGe
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitCompressionLossLeOfCommonZeroDiagonalBasis
import AFTD.Kb.Tcs.QubitCompressionLossRigidityOfCommonZeroDiagonalBasis
import AFTD.Kb.Tcs.QubitCompressionLossFlatPhaseBound
import AFTD.Kb.Tcs.QubitCompressionLoss

/-!
# qubit_compression_loss_of_commutator_energy_bounds

Topic: quantum   Node: 1217558cd8ba

Provenance: helper lemma. OP-3544, IN-2261. The sharp critical-dimension compression problem is motivated by the loss in arXiv:2612.14414 equation (3). This proposed route uses the commutators of the original matrices, with no commutators against their diagonal parts. Experiments 67087, 67112, 67114.

Assume both of the following universal implications for all sizes n≥4. For every n≥4 and every family A of n−1 trace-orthonormal traceless Hermitian complex n by n matrices, suppose that the standard basis globally minimizes the summed squared moduli D of all diagonal entries over simultaneous unitary changes of basis. Then the sum over all ordered pairs i,j of the squared Frobenius norms of A_i A_j−A_j A_i is at least 6nD. For every n≥4 and every family A of n−1 trace-orthonormal traceless Hermitian complex n by n matrices, suppose that the standard basis globally minimizes the summed squared moduli D of all diagonal entries over simultaneous unitary changes of basis. Suppose also D>0 and the compression loss is at least 2/n at every complex n by two frame with orthonormal columns. Then the sum over all ordered pairs i,j of the squared Frobenius norms of A_i A_j−A_j A_i is strictly less than 6nD. Then for any n≥4 and any family satisfying just the Hermitian, traceless and trace orthonormality conditions, in any basis, there exists a complex orthonormal two-frame of loss at most 2/n. Also, all such frames have loss at least 2/n if and only if the family commutes.
-/

theorem qubit_compression_loss_of_commutator_energy_bounds 
    (low : ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    6 * (n:ℝ) * QFlat.diagMass A ≤ (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re))
    (high : ∀ (n : ℕ), 4 ≤ n → ∀ A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (A i).IsHermitian) → (∀ i, (A i).trace = 0) →
    (∀ i j, (A i * A j).trace = if i=j then 1 else 0) →
    (∀ U : Matrix (Fin n) (Fin n) ℂ, U.conjTranspose * U = 1 →
      QFlat.diagMass A ≤ QFlat.diagMass (QFlat.changeBasis A U)) →
    0 < QFlat.diagMass A →
    (∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 → 2/(n:ℝ) ≤ qubit_compression_loss A Q) →
    (∑ i, ∑ j, ((A i * A j - A j * A i).conjTranspose * (A i * A j - A j * A i)).trace.re) < 6 * (n:ℝ) * QFlat.diagMass A)
    (n : ℕ) (hn : 4 ≤ n)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0) :
    (∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧ qubit_compression_loss A Q ≤ 2/(n:ℝ)) ∧
    ((∀ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 → 2/(n:ℝ) ≤ qubit_compression_loss A Q) ↔
      ∀ i j, A i * A j = A j * A i) := by
  have cont : Continuous (fun U => QFlat.diagMass (QFlat.changeBasis A U)) := by
    unfold QFlat.diagMass QFlat.changeBasis
    fun_prop
  obtain ⟨U,hU,hm⟩ := (QFlat.compact n).exists_isMinOn ⟨1,by simp⟩ cont.continuousOn
  change U.conjTranspose * U = 1 at hU
  have hu : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  let F := QFlat.changeBasis A U
  have ft : ∀ i, (F i).trace = 0 := by
    intro i
    unfold F QFlat.changeBasis
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul,ht i]
  have mn : ∀ V : Matrix (Fin n) (Fin n) ℂ, V.conjTranspose * V = 1 →
      QFlat.diagMass F ≤ QFlat.diagMass (QFlat.changeBasis F V) := by
    intro V hV
    have hUV : (U*V).conjTranspose*(U*V) = 1 := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,hV]
    have e : QFlat.changeBasis F V = QFlat.changeBasis A (U * V) := by
      funext i
      simp only [F,QFlat.changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [e]
    exact hm hUV
  have H : QFlat.herm F := QFlat.changeH hH U
  have G : QFlat.gram F := QFlat.changeG hg U hU
  have fz : QFlat.large A → ∀ i a, (U.conjTranspose * A i * U) a a = 0 := by
    intro hl
    have fl : QFlat.large F := by
      intro Q hQ
      unfold F QFlat.changeBasis
      rw [qubit_compression_loss_unitary_conj]
      apply hl
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,hQ]
    have d : QFlat.diagMass F ≤ 0 := le_of_not_gt (fun h =>
      (not_lt_of_ge (low n hn F H ft G mn)) (high n hn F H ft G mn h fl))
    intro i a
    have e : Complex.normSq (F i a a) ≤ QFlat.diagMass F := by
      apply le_trans _ (Finset.single_le_sum (f := fun j => ∑ k, Complex.normSq (F j k k))
        (fun j _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun k => Complex.normSq (F i k k))
        (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ a)
    exact Complex.normSq_eq_zero.mp (le_antisymm (e.trans d) (Complex.normSq_nonneg _))
  have h1 : ∀ i, (A i * A i).trace = 1 := by intro i; simp [hg]
  refine ⟨?_,?_,fun hc => qubit_compression_loss_commuting_family_ge n (by omega) A hH ht hg hc⟩
  · by_contra! h
    exact (not_exists.mpr (fun Q => fun hQ => not_le_of_gt (h Q hQ.1) hQ.2))
      (qubit_compression_loss_le_of_common_zero_diagonal_basis n (by omega) A hH h1 U hU
        (fz (fun Q hQ => (h Q hQ).le)))
  · intro hl
    refine qubit_compression_loss_rigidity_of_common_zero_diagonal_basis n (by omega) A hH ?_ U hU
      (fz hl) hl
    simp only [h1,Complex.one_re,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
