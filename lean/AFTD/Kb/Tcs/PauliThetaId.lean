import AFTD.Prelude
import AFTD.Kb.Tcs.PauliTheta
import AFTD.Kb.Tcs.PauliBasis
import AFTD.Kb.GameTheoryEconomics.IsIdenticallyOrderedZero

/-!
# pauli_theta_id

Topic: quantum   Node: 2b8ce3194fde

Provenance: helper lemma. arXiv:2611.34872, eq. (3)

For any natural number n, the real sign factor pauli_theta evaluated on the all-identity Pauli string (fun _ : Fin n => PauliBasis.I) equals 1.
-/

/-- The sign factor pauli_theta of the all-identity Pauli string is 1. -/
lemma pauli_theta_id (n : ℕ) :
    pauli_theta (fun _ : Fin n => PauliBasis.I) = 1 := by first | exact is_identically_ordered_zero | (apply is_identically_ordered_zero <;> assumption) | (apply is_identically_ordered_zero <;> simp_all) | simpa using is_identically_ordered_zero | (simp only [PauliBasis, pauli_theta] at *; first | exact is_identically_ordered_zero | (apply is_identically_ordered_zero <;> assumption) | (apply is_identically_ordered_zero <;> simp_all) | simpa using is_identically_ordered_zero)
