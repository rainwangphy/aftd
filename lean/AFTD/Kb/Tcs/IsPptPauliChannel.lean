import AFTD.Prelude
import AFTD.Kb.Tcs.InstFintypePauliString
import AFTD.Kb.Tcs.PauliString
import AFTD.Kb.Tcs.PauliChoiMatrix

/-!
# is_ppt_pauli_channel

Topic: quantum   Node: 20f4ef8ab8cc

Provenance: formalization of a published result. Source: arXiv:2611.34872, Definition 2

A probability distribution p on n-qubit Pauli strings defines a PPT Pauli channel if each p(P) >= 0, sum_P p(P) = 1, and the partial transpose on the second factor of its Choi matrix is positive semidefinite.
-/

open scoped BigOperators in
open scoped ComplexOrder in
/-- A Pauli channel is PPT if its error rates form a probability distribution and the partial transpose of its Choi matrix is positive semidefinite. -/
def is_ppt_pauli_channel {n : ℕ} (p : PauliString n → ℝ) : Prop :=
  (∀ P, 0 ≤ p P) ∧ (∑ P, p P = 1) ∧
  (Matrix.of fun (p₁ q₁ : (Fin n → Fin 2) × (Fin n → Fin 2)) =>
    pauli_choi_matrix p (p₁.1, q₁.2) (q₁.1, p₁.2)).PosSemidef
