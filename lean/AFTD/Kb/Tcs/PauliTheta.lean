import AFTD.Prelude
import AFTD.Kb.Tcs.PauliBasis
import AFTD.Kb.Tcs.PauliString

/-!
# pauli_theta

Topic: quantum   Node: 7c655783fa57

Provenance: formalization of a published result. Source: arXiv:2611.34872, eq. (3)

For an implicit natural number n and a Pauli string P : PauliString n, pauli_theta P is the real sign factor (-1 : ℝ) ^ k in ℝ, where k is the number of coordinates i : Fin n such that P i = PauliBasis.Y.
-/

open Classical in
/-- The real sign factor (-1)^(#Y in P) under computational basis matrix transposition for a Pauli string P. -/
noncomputable def pauli_theta {n : ℕ} (P : PauliString n) : ℝ := (-1 : ℝ) ^ (Finset.card (Finset.filter (fun i => P i = PauliBasis.Y) Finset.univ))
