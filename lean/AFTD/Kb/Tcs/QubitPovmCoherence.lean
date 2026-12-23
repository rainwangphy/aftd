import AFTD.Prelude
import AFTD.Kb.Tcs.MatrixIsometry

/-!
# qubit_povm_coherence

Topic: quantum   Node: ad00d2f51c95

Provenance: original. Related work: arXiv:2612.14414

For any finite family of complex n by n effects E indexed by ι, take the real supremum of the sum over outcomes i of the square roots of the real parts of det(Q* Eᵢ Q) over n by 2 complex isometries Q. If readable is true, also require (Q* Eᵢ Q)₀₁ = 0 for every outcome i.
-/

/-- Qubit POVM coherence: supremum of sum of square roots of determinant real parts of compressed effects over 2-frames, unconstrained (readable = false) or readable (readable = true). -/
noncomputable def qubit_povm_coherence {ι : Type} [Fintype ι] {n : ℕ}
    (E : ι → Matrix (Fin n) (Fin n) ℂ) (readable : Bool) : ℝ := sSup {r | ∃ Q : Matrix (Fin n) (Fin 2) ℂ, Q.Isometry ∧
    (readable = true → ∀ i, (Q.conjTranspose * E i * Q) 0 1 = 0) ∧
    r = ∑ i, Real.sqrt (Q.conjTranspose * E i * Q).det.re}
