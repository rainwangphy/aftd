import AFTD.Prelude
import AFTD.Kb.Tcs.IsPosLorentzian
import AFTD.Kb.Tcs.HypermetricRatio

/-!
# hypermetric_optimal_constant

Topic: combinatorics   Node: 675df31a47fa

Provenance: formalization of a published result. Source: arXiv:2612.38194 Section 1, line 355

The optimal bounding constant C(h) is the supremum of R_h(P) over all strictly positive Lorentzian matrices P.
-/

/-- The optimal bounding constant C(h) = sup_{P ∈ L_n^+} R_h(P). -/
noncomputable def hypermetric_optimal_constant {n : ℕ} (h : Fin n → ℤ) : ℝ := sSup { r | ∃ P : Matrix (Fin n) (Fin n) ℝ, is_pos_lorentzian P ∧ r = hypermetric_ratio P h }
