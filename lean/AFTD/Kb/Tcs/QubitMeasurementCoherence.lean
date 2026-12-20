import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixIsometry

/-!
# qubit_measurement_coherence

Topic: quantum   Node: 3f97aa2b42cf

Provenance: helper lemma. Definition for OP-4063, the comparison of qubit coherence with skew matrix cuts.

For n complex n by n effects E, take the real supremum of the sum over outcomes i of the square roots of the real parts of det(Q* Eᵢ Q) over n by 2 complex isometries Q. If readable is true require also (Q* Eᵢ Q)₀₁ = 0 for every i. The empty supremum is zero.
-/

/-- For n complex n by n effects E, take the real supremum of the sum over outcomes i of the square roots of the real parts of det(Q* Eᵢ Q) over n by 2 complex isometries Q. If readable is true require also (Q* Eᵢ Q)₀₁ = 0 for every i. The empty supremum is zero. -/
noncomputable def qubit_measurement_coherence {n : ℕ}
    (E : Fin n → Matrix (Fin n) (Fin n) ℂ) (readable : Bool) : ℝ :=
  sSup {r | ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.Isometry ∧
    (readable = true → ∀ i, (Q.conjTranspose * E i * Q) 0 1 = 0) ∧
    r = ∑ i, Real.sqrt (Q.conjTranspose * E i * Q).det.re}
