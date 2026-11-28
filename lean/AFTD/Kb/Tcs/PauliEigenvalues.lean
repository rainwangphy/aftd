import AFTD.Prelude
import AFTD.Kb.Tcs.PauliCommFactor
import AFTD.Kb.Tcs.PauliString
import AFTD.Kb.Tcs.InstFintypePauliString

/-!
# pauli_eigenvalues

Topic: quantum   Node: cb7b1ebbb03f

Provenance: formalization of a published result. Source: arXiv:2611.34872, line 169

For an implicit natural number n, a probability distribution p : PauliString n → ℝ, and a Pauli string a : PauliString n, pauli_eigenvalues p a is the real number in ℝ defined as the sum over all Pauli strings b : PauliString n of p b * pauli_comm_factor a b.
-/

open Classical in
open scoped BigOperators in
/-- The Pauli eigenvalues lambda_a = sum_b p_b (-1)^[a,b] of a Pauli channel with error rates p. -/
noncomputable def pauli_eigenvalues {n : ℕ} (p : PauliString n → ℝ) (a : PauliString n) : ℝ := ∑ b : PauliString n, p b * pauli_comm_factor a b
