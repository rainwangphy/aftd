import AFTD.Prelude
import AFTD.Kb.Tcs.PauliTheta
import AFTD.Kb.Tcs.PauliCommFactor
import AFTD.Kb.Tcs.PauliEigenvalues
import AFTD.Kb.Tcs.PauliString
import AFTD.Kb.Tcs.InstFintypePauliString

/-!
# ppt_pauli_error_rates

Topic: quantum   Node: c4a09bd5292d

Provenance: formalization of a published result. Source: arXiv:2611.34872, eq. (4)

For an implicit natural number n, a function p : PauliString n → ℝ, and a Pauli string b : PauliString n, ppt_pauli_error_rates p b is the real number in ℝ defined as ((1 : ℝ) / (4 : ℝ)^n) * ∑ a : PauliString n, pauli_theta a * pauli_eigenvalues p a * pauli_comm_factor a b.
-/

open Classical in
open scoped BigOperators in
/-- The transformed error rates q_b = 4^(-n) sum_a theta_a lambda_a (-1)^[a,b] of T o E. -/
noncomputable def ppt_pauli_error_rates {n : ℕ} (p : PauliString n → ℝ) (b : PauliString n) : ℝ := ((1 : ℝ) / (4 : ℝ)^n) * ∑ a : PauliString n, pauli_theta a * pauli_eigenvalues p a * pauli_comm_factor a b
