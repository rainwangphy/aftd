import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSkewCutPovmUpper
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.MatrixCoordinateCutRatio
import AFTD.Kb.Tcs.IsPovm

/-!
# povm_ratio_approximates_skew_minimum

Topic: quantum   Node: 5db7c4ef0263

Provenance: helper lemma. step towards qubit_measurement_zero_error_coherence_ratio

Upper-bound half: for every ε > 0 and every dimension n ≥ 3, if c is the attained minimum of the coordinate cut ratio over nonzero complex skew-symmetric n by n matrices, then some n-outcome POVM on complex n-space has positive free coherence and zero-error-to-free coherence ratio strictly below c + ε.
-/

/-- Upper-bound half of the parent: POVMs approach the skew minimum. -/
theorem povm_ratio_approximates_skew_minimum (n : ℕ) (hn : 3 ≤ n) {c : ℝ} (hmin : IsLeast {r : ℝ | ∃ S : Matrix (Fin n) (Fin n) ℂ, S ≠ 0 ∧ S.transpose = -S ∧ r = matrix_coordinate_cut_ratio S} c) {ε : ℝ} (hε : 0 < ε) : ∃ E : Fin n → Matrix (Fin n) (Fin n) ℂ, is_povm n E ∧ 0 < qubit_measurement_coherence E false ∧ qubit_measurement_coherence E true / qubit_measurement_coherence E false < c + ε := by
  obtain ⟨S,hnz,hs,rfl⟩ := hmin.1
  exact qubit_skew_cut_povm_upper S hnz hs hε
