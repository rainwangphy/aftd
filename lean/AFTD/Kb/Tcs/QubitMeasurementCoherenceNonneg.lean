import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixIsometry
import AFTD.Kb.Tcs.QubitMeasurementCoherence

/-!
# qubit_measurement_coherence_nonneg

Topic: quantum   Node: 3122cce3df2b

Provenance: helper lemma. step towards qubit_measurement_zero_error_coherence_ratio

For every finite family of complex n by n effects and either value of the readable flag, the measurement coherence is a nonnegative real number (both coherence functionals are suprema of sums of square roots).
-/

/-- The measurement coherence functionals are nonnegative. -/
theorem qubit_measurement_coherence_nonneg {n : ℕ} (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (b : Bool) : 0 ≤ qubit_measurement_coherence E b := by
  apply Real.sSup_nonneg
  rintro _ ⟨Q,_,_,rfl⟩
  exact Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
