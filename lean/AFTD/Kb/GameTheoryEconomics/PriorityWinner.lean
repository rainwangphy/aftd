import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# priority_winner

Topic: mechanism_design   Node: af3eb768d57f

Provenance: formalization of a published result. Source: arXiv:2612.01633 Section 4

A bidder i wins under a score profile w and a linear priority tie-breaking order on bidders if for every rival j, either w_j < w_i, or w_i = w_j and i ≤ j.
-/

/-- Consistent tie-breaking winner under a fixed linear priority order on bidders. -/
def priority_winner {ι : Type*} [LinearOrder ι] (w : ι → ℝ) (i : ι) : Prop := ∀ j : ι, w j < w i ∨ (w i = w j ∧ i ≤ j)
