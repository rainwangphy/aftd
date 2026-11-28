import AFTD.Prelude
import AFTD.Kb.Tcs.PauliBasis
import AFTD.Kb.Tcs.PauliString

/-!
# pauli_comm_factor

Topic: quantum   Node: 9db2bfefa81d

Provenance: formalization of a published result. Source: arXiv:2611.34872, eq. (2)

For an implicit natural number n and two Pauli strings a b : PauliString n, pauli_comm_factor a b is the real sign factor (-1 : ℝ) ^ k in ℝ, where k is the number of coordinates i : Fin n such that a i ≠ PauliBasis.I, b i ≠ PauliBasis.I, and a i ≠ b i.
-/

open Classical in
/-- The commutation sign factor (-1)^[a,b] in ℝ between Pauli strings a and b. -/
noncomputable def pauli_comm_factor {n : ℕ} (a b : PauliString n) : ℝ := (-1 : ℝ) ^ (Finset.card (Finset.filter (fun i => a i ≠ PauliBasis.I ∧ b i ≠ PauliBasis.I ∧ a i ≠ b i) Finset.univ))
