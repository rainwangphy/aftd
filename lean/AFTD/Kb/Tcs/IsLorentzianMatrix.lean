import AFTD.Prelude

/-!
# is_lorentzian_matrix

Topic: combinatorics   Node: eecd8e9c1322

Provenance: formalization of a published result. Source: arXiv:2612.49452, Sec. 1.1

A real symmetric matrix with non-negative entries is Lorentzian if it has exactly one positive eigenvalue.
-/

/-- A real symmetric matrix with non-negative entries is Lorentzian if it has exactly one positive eigenvalue. -/
def is_lorentzian_matrix {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) : Prop := A.IsHermitian ∧ (∀ i j, 0 ≤ A i j) ∧
    ∀ (hA : A.IsHermitian), Fintype.card {i : n // 0 < hA.eigenvalues i} = 1
