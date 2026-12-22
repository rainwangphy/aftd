import AFTD.Prelude
import AFTD.Kb.Physics.QubitMaxDiagonalFraction
import AFTD.Kb.Physics.QubitMinNormalizedLoss
import AFTD.Kb.Tcs.QubitCompressionLossOffDiagonalUpperBound
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossStrictNearDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossNonneg
import AFTD.Kb.Tcs.Wt

/-!
# qubit_compression_loss_phase_average_envelope

Topic: quantum_mechanics   Node: 797669867d81

Provenance: formalization of a published result. Source: scout/2612-14414-rank-two-scalar-compressions-and-the-dimension-threshold-fo.md

For every natural number n ≥ 3 and every family A of n−1 traceless Hermitian complex n by n matrices with trace(A i * A i) = 1 for all i, the normalized minimum qubit compression loss qubit_min_normalized_loss n A is at most 1 + (n - 2) * (1 - qubit_max_diagonal_fraction n A) / (2n).
-/

open Matrix Complex BigOperators

private lemma qubit_compression_loss_phase_average_envelope_entry_diag_add_off {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ) :
    (∑ a : Fin n, Complex.normSq (X a a)) + QAverage.wt X =
      ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (X a b) := by
  rw [QAverage.wt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsplit : (∑ b : Fin n, Complex.normSq (if a = b then 0 else X a b))
      = ∑ b ∈ Finset.univ.erase a, Complex.normSq (X a b) := by
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
      (fun b => Complex.normSq (if a = b then 0 else X a b)) (Finset.mem_univ a)]
    simp only [if_true, Complex.normSq_zero, zero_add]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hb))]
  rw [hsplit, ← Finset.add_sum_erase (Finset.univ : Finset (Fin n))
    (fun b => Complex.normSq (X a b)) (Finset.mem_univ a)]

private lemma qubit_compression_loss_phase_average_envelope_sum_normSq_eq_one {n : ℕ}
    (X : Matrix (Fin n) (Fin n) ℂ)
    (hH : X.IsHermitian) (hq : (X * X).trace = 1) :
    ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (X a b) = 1 := by
  have h := congrArg Complex.re hq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum,
    Complex.one_re] at h
  rw [← h]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← hH.apply b a]
  simp [Complex.normSq_apply]

private lemma qubit_compression_loss_phase_average_envelope_diag_add_mass {n : ℕ}
    (hn : 1 ≤ n) (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (hq : ∀ j, (A j * A j).trace = 1) :
    QFlat.diagMass A + QAverage.mass A = (n : ℝ) - 1 := by
  have hsplit : QFlat.diagMass A + QAverage.mass A =
      ∑ j : Fin (n - 1), ∑ a : Fin n, ∑ b : Fin n, Complex.normSq (A j a b) := by
    rw [QFlat.diagMass, QAverage.mass, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact qubit_compression_loss_phase_average_envelope_entry_diag_add_off (A j)
  rw [hsplit]
  simp only [qubit_compression_loss_phase_average_envelope_sum_normSq_eq_one
    (A _) (hH _) (hq _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hn, Nat.cast_one]

private lemma qubit_compression_loss_phase_average_envelope_mass_nonneg
    {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ QAverage.mass A := by
  simp only [QAverage.mass, QAverage.wt]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ =>
    Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _

private lemma qubit_compression_loss_phase_average_envelope_diagMass_le_unitary
    {n : ℕ} (hn : 1 ≤ n) (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ j, (A j).IsHermitian) (ht : ∀ j, (A j).trace = 0)
    (hq : ∀ j, (A j * A j).trace = 1)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1) :
    QFlat.diagMass (QFlat.changeBasis A U) ≤ (n : ℝ) - 1 := by
  obtain ⟨hH', hq', _⟩ := QAverage.act_all (A := A) hH hq ht U hU
  have hsum := qubit_compression_loss_phase_average_envelope_diag_add_mass
    hn (QAverage.act A U) hH' hq'
  have hmass := qubit_compression_loss_phase_average_envelope_mass_nonneg
    (QAverage.act A U)
  change QFlat.diagMass (QAverage.act A U) ≤ (n : ℝ) - 1
  linarith

/-- The phase-average upper envelope relating normalized loss to diagonal fraction. -/
theorem qubit_compression_loss_phase_average_envelope (n : ℕ) (_ : 3 ≤ n)
    (A : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hq : ∀ i, (A i * A i).trace = 1) :
    qubit_min_normalized_loss n A ≤ 1 + ((n : ℝ) - 2) * (1 - qubit_max_diagonal_fraction n A) / (2 * (n : ℝ)) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hN3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ‹3 ≤ n›
  have hNpos : 0 < (n : ℝ) := by linarith
  have hPpos : 0 < (n : ℝ) - 1 := by linarith
  have hNm2pos : 0 < (n : ℝ) - 2 := by linarith
  let S : Set ℝ := {f | ∃ U : Matrix (Fin n) (Fin n) ℂ,
    U.conjTranspose * U = 1 ∧ f = 1 / ((n : ℝ) - 1) *
      QFlat.diagMass (QFlat.changeBasis A U)}
  have hD : qubit_max_diagonal_fraction n A = sSup S := rfl
  have hSne : S.Nonempty := by
    refine ⟨1 / ((n : ℝ) - 1) * QFlat.diagMass (QFlat.changeBasis A 1), ?_⟩
    refine ⟨1, ?_, rfl⟩
    simp
  have hSbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro f ⟨U, hU, rfl⟩
    have hdiag := qubit_compression_loss_phase_average_envelope_diagMass_le_unitary
      hn1 A hH ht hq U hU
    have hcoef : 0 ≤ 1 / ((n : ℝ) - 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hdiag hcoef
    have hone : 1 / ((n : ℝ) - 1) * ((n : ℝ) - 1) = 1 := by
      field_simp [ne_of_gt hPpos]
    rwa [hone] at hmul
  apply le_of_forall_pos_le_add
  intro η hη
  have hltD : qubit_max_diagonal_fraction n A - η < sSup S := by
    rw [← hD]; linarith
  obtain ⟨f, hfS, hfgt⟩ := (lt_csSup_iff hSbdd hSne).mp hltD
  obtain ⟨U, hU, hfeq⟩ := hfS
  let B : Fin (n - 1) → Matrix (Fin n) (Fin n) ℂ := QAverage.act A U
  obtain ⟨hHB, hqB, htB⟩ := QAverage.act_all (A := A) hH hq ht U hU
  have hdiag_gt : ((n : ℝ) - 1) * (qubit_max_diagonal_fraction n A - η) <
      QFlat.diagMass B := by
    have hmul := mul_lt_mul_of_pos_left hfgt hPpos
    have hdiag_eq : ((n : ℝ) - 1) *
        (1 / ((n : ℝ) - 1) * QFlat.diagMass (QFlat.changeBasis A U)) =
        QFlat.diagMass B := by
      change ((n : ℝ) - 1) *
        (1 / ((n : ℝ) - 1) * QFlat.diagMass (QAverage.act A U)) =
        QFlat.diagMass (QAverage.act A U)
      field_simp [ne_of_gt hPpos]
    calc ((n : ℝ) - 1) * (qubit_max_diagonal_fraction n A - η)
        < ((n : ℝ) - 1) * f := hmul
      _ = QFlat.diagMass B := by rw [hfeq]; exact hdiag_eq
  have hsumB := qubit_compression_loss_phase_average_envelope_diag_add_mass
    hn1 B hHB hqB
  have hmass_lt : QAverage.mass B <
      ((n : ℝ) - 1) * (1 - qubit_max_diagonal_fraction n A) + ((n : ℝ) - 1) * η := by
    nlinarith [hsumB, hdiag_gt]
  obtain ⟨Q, hQ, hoff⟩ := qubit_compression_loss_off_diagonal_upper_bound
    n (n - 1) ‹3 ≤ n› B hHB htB hqB
  have hoff' : (n : ℝ)^2 * ((n : ℝ) - 1) * qubit_compression_loss B Q ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) +
        ((n : ℝ) - 2) * QAverage.mass B := by
    simpa [QAverage.mass, QAverage.wt, Nat.cast_sub hn1, Nat.cast_one] using hoff
  have hbound : (n : ℝ)^2 * ((n : ℝ) - 1) * qubit_compression_loss B Q ≤
      2 * (n : ℝ) * ((n : ℝ) - 1) +
        ((n : ℝ) - 2) * (((n : ℝ) - 1) * (1 - qubit_max_diagonal_fraction n A) +
          ((n : ℝ) - 1) * η) := by
    nlinarith [hoff', hmass_lt, hNm2pos]
  have hden : 0 < 2 * (n : ℝ) * ((n : ℝ) - 1) := by positivity
  have hdiv := div_le_div_of_nonneg_right hbound (le_of_lt hden)
  have hcoeff : ((n : ℝ)^2 * ((n : ℝ) - 1) * qubit_compression_loss B Q) /
        (2 * (n : ℝ) * ((n : ℝ) - 1)) =
      ((n : ℝ) / 2) * qubit_compression_loss B Q := by
    field_simp [ne_of_gt hNpos, ne_of_gt hPpos]
  have hnorm : ((n : ℝ) / 2) * qubit_compression_loss B Q ≤
      (2 * (n : ℝ) * ((n : ℝ) - 1) +
        ((n : ℝ) - 2) * (((n : ℝ) - 1) * (1 - qubit_max_diagonal_fraction n A) +
          ((n : ℝ) - 1) * η)) / (2 * (n : ℝ) * ((n : ℝ) - 1)) := by
    simpa [hcoeff] using hdiv
  have hrhs : (2 * (n : ℝ) * ((n : ℝ) - 1) +
        ((n : ℝ) - 2) * (((n : ℝ) - 1) * (1 - qubit_max_diagonal_fraction n A) +
          ((n : ℝ) - 1) * η)) / (2 * (n : ℝ) * ((n : ℝ) - 1)) =
      1 + ((n : ℝ) - 2) * (1 - qubit_max_diagonal_fraction n A) / (2 * (n : ℝ)) +
        ((n : ℝ) - 2) * η / (2 * (n : ℝ)) := by
    field_simp [ne_of_gt hNpos, ne_of_gt hPpos]
    ring
  have herr : ((n : ℝ) - 2) * η / (2 * (n : ℝ)) ≤ η := by
    have hr : ((n : ℝ) - 2) / (2 * (n : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ((n : ℝ) - 2) * η / (2 * (n : ℝ))
        = (((n : ℝ) - 2) / (2 * (n : ℝ))) * η := by ring
      _ ≤ 1 * η := mul_le_mul_of_nonneg_right hr (le_of_lt hη)
      _ = η := one_mul η
  obtain ⟨hQ', hloss_eq⟩ := QAverage.liftQ A U hU Q hQ
  let T : Set ℝ := {z | ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
    z = (n : ℝ) / 2 * qubit_compression_loss A Q}
  have hTdef : qubit_min_normalized_loss n A = sInf T := rfl
  have hTbdd : BddBelow T := by
    refine ⟨0, ?_⟩
    rintro z ⟨Q0, _, rfl⟩
    exact mul_nonneg (by positivity) (qubit_compression_loss_nonneg A Q0)
  have hmin : qubit_min_normalized_loss n A ≤
      (n : ℝ) / 2 * qubit_compression_loss A (U * Q) := by
    rw [hTdef]
    exact csInf_le hTbdd ⟨U * Q, hQ', rfl⟩
  have hmin' : qubit_min_normalized_loss n A ≤ (n : ℝ) / 2 * qubit_compression_loss B Q := by
    rwa [hloss_eq] at hmin
  calc qubit_min_normalized_loss n A
      ≤ ((n : ℝ) / 2) * qubit_compression_loss B Q := hmin'
    _ ≤ 1 + ((n : ℝ) - 2) * (1 - qubit_max_diagonal_fraction n A) / (2 * (n : ℝ)) +
          ((n : ℝ) - 2) * η / (2 * (n : ℝ)) := by
        rw [hrhs] at hnorm
        exact hnorm
    _ ≤ 1 + ((n : ℝ) - 2) * (1 - qubit_max_diagonal_fraction n A) / (2 * (n : ℝ)) + η := by
        linarith [herr]
