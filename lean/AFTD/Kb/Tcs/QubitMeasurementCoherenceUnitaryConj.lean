import AFTD.Prelude
import AFTD.Kb.Tcs.QubitMeasurementCoherence
import AFTD.Kb.Tcs.MatrixIsometry

/-!
# qubit_measurement_coherence_unitary_conj

Topic: quantum   Node: 67351be26aa5

Provenance: helper lemma. step towards qubit_measurement_zero_error_coherence_ratio

Conjugating every effect of a family by a unitary matrix leaves both coherence functionals unchanged, with the same readable flag.
-/

open scoped Matrix

/-- Both coherence functionals are invariant under unitary conjugation of the effects. -/
theorem qubit_measurement_coherence_unitary_conj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : U.conjTranspose * U = 1) (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (b : Bool) : qubit_measurement_coherence (fun i => U * E i * U.conjTranspose) b = qubit_measurement_coherence E b := by
  have hv := mul_eq_one_comm.mp hU
  unfold qubit_measurement_coherence
  congr 1
  ext r
  constructor
  · rintro ⟨Q,hQ,h,rfl⟩
    refine ⟨Uᴴ * Q, ?_,?_,?_⟩
    · unfold Matrix.Isometry at *
      simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ,hv,Matrix.one_mul,hQ]
    · simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using h
    · simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  · rintro ⟨Q,hQ,h,rfl⟩
    have eq (i : Fin n) :
        (U * Q)ᴴ * (U * E i * Uᴴ) * (U * Q) = Qᴴ * E i * Q := by
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul]
    refine ⟨U * Q,?_,?_,?_⟩
    · unfold Matrix.Isometry at *
      simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ U,hU,Matrix.one_mul,hQ]
    · simpa only [eq] using h
    · simp only [eq]
