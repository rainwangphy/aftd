import AFTD.Prelude
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.MatrixIsometry

/-!
# qubit_measurement_coherence_empty

Topic: quantum   Node: bdbd3864e38d

Provenance: helper lemma. Auxiliary result for the coherence and coordinate cut comparison in OP-4063.

If there is no isometric encoding making the upper off-diagonal entry of every compressed effect zero, the readable coherence is zero.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

theorem qubit_measurement_coherence_empty {n : ℕ} (E : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (h : ¬ ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.Isometry ∧ ∀ i, (Qᴴ * E i * Q) 0 1 = 0) :
    qubit_measurement_coherence E true = 0 := by
  unfold qubit_measurement_coherence
  convert Real.sSup_empty using 2
  ext r
  constructor
  · rintro ⟨Q, hQ, he, -⟩
    exact (h ⟨Q, hQ, he rfl⟩).elim
  · simp
