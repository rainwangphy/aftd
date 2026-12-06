import AFTD.Prelude
import AFTD.Kb.Tcs.CliffordT

/-!
# cliffordJ

Topic: quantum   Node: b68dbb8b7aed

Provenance: formalization of a published result. Source: arXiv:2612.05055 Eq. (17)

The normalized sum J = (1 / √n) ∑_{i=1}^n T_i of the n Clifford generators on n qubits.
-/

/-- The normalized sum J = (1 / sqrt(n)) sum_i T_i of the n Clifford generators on n qubits. -/
noncomputable def cliffordJ (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (1 / (Real.sqrt n : ℂ)) • ∑ i : Fin n, cliffordT n i
