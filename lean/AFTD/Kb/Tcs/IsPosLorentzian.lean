import AFTD.Prelude

/-!
# is_pos_lorentzian

Topic: combinatorics   Node: d41c3bb212ba

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 1

A real symmetric matrix with strictly positive entries is positive Lorentzian if it has at most one positive eigenvalue.
-/

/-- A real symmetric matrix with strictly positive entries and at most one positive eigenvalue. -/
def is_pos_lorentzian {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) : Prop := P.IsHermitian ∧ (∀ i j, 0 < P i j) ∧
    ∀ (hP : P.IsHermitian), Fintype.card {i : Fin (Fintype.card n) // 0 < hP.eigenvalues₀ i} ≤ 1
