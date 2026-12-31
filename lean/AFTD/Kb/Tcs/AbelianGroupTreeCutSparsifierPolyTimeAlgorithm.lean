import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedTree
import AFTD.Kb.Tcs.TreeDominates
import AFTD.Kb.Tcs.TreeQualityLe

/-!
# AbelianGroupTreeCutSparsifierPolyTimeAlgorithm

Topic: algorithms   Node: b0f241389708

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:6184

A deterministic polynomial-time algorithm for constructing dominating tree cut sparsifiers on finite abelian groups consists of a function sparsify returning a capacitated tree and step count bounded by a polynomial in |G| + 1, such that for symmetric nonnegative rational weights w vanishing at 0, the tree dominates w and has quality at most (q/2) log_2 |G| for every upper bound q on element orders.
-/

/-- A polynomial-time algorithm constructing dominating tree cut sparsifiers of logarithmic quality on finite abelian groups. -/
structure AbelianGroupTreeCutSparsifierPolyTimeAlgorithm where
  sparsify : (G : Type) → [AddCommGroup G] → [Fintype G] → [DecidableEq G] → (G → ℚ) → CapacitatedTree G × ℕ
  step_bound : ∃ C : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (w : G → ℚ),
    (sparsify G w).2 ≤ (Fintype.card G + 1) ^ C
  dominates : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (w : G → ℚ)
    (_hw_nonneg : ∀ g, 0 ≤ w g) (_hw_zero : w 0 = 0) (_hw_symm : ∀ g, w (-g) = w g),
    tree_dominates (sparsify G w).1 w
  quality : ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] (w : G → ℚ)
    (_hw_nonneg : ∀ g, 0 ≤ w g) (_hw_zero : w 0 = 0) (_hw_symm : ∀ g, w (-g) = w g)
    (q : ℝ) (_hq : ∀ g : G, (addOrderOf g : ℝ) ≤ q),
    tree_quality_le (sparsify G w).1 w (q / 2 * Real.logb 2 (Fintype.card G : ℝ))
