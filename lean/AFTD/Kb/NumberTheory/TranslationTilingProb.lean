import AFTD.Prelude
import AFTD.Kb.NumberTheory.TilesIntegers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# translation_tiling_prob

Topic: elementary_number_theory   Node: 7df74f8ed6b0

Provenance: formalization of a published result. Source: arXiv:2612.28014 Section 1

For integers m and W, the probability P_m(W) that a uniformly chosen m-element subset of {0, 1, ..., W - 1} tiles the integers ℤ by translation, defined as the number of such tiling subsets divided by (W choose m).
-/

/-- The probability that a uniformly chosen m-element subset of {0, ..., W - 1} tiles ℤ by translation. -/
noncomputable def translation_tiling_prob (m W : ℕ) : ℝ := open scoped Classical in
  ((((Finset.Ico (0 : ℤ) (W : ℤ)).powersetCard m).filter tiles_integers).card : ℝ) /
    (Nat.choose W m : ℝ)
