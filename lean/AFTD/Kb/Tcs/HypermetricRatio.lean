import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# hypermetric_ratio

Topic: combinatorics   Node: e53df1da0d4d

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 1, line 326

The hypermetric ratio R_h(P) is the product of P_ii^{h_i(h_i-1)/2} over all i and P_ij^{h_i h_j} over all i < j.
-/

/-- The hypermetric monomial ratio R_h(P) for a weight vector h and matrix P. -/
noncomputable def hypermetric_ratio {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (h : Fin n → ℤ) : ℝ := (∏ i : Fin n, (P i i) ^ ((h i * (h i - 1)) / 2)) *
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (P i j) ^ (h i * h j)
