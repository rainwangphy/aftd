import AFTD.Prelude
import AFTD.Kb.Tcs.MarginComplexity

/-!
# margin_complexity_rigidity

Topic: communication   Node: e496879ddd6e

Provenance: formalization of a published result. Source: arXiv:2612.35214 Section 2.2

The margin complexity rigidity mcr(A, s) of an N × N matrix A is the infimum of the margin complexity mc(S) over all N × N sign matrices S at Hamming distance at most s from A.
-/

open scoped Classical in
/-- Margin complexity rigidity mcr(A, s) under at most s sign changes. -/
noncomputable def margin_complexity_rigidity (N : ℕ) (A : Matrix (Fin N) (Fin N) ℝ) (s : ℕ) : ℝ := sInf {c : ℝ | ∃ S : Matrix (Fin N) (Fin N) ℝ,
    (∀ x y, S x y = 1 ∨ S x y = -1) ∧
    (Finset.univ.filter (fun p : Fin N × Fin N ↦ A p.1 p.2 ≠ S p.1 p.2)).card ≤ s ∧
    margin_complexity N S ≤ c}
