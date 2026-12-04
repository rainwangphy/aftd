import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostFirstBestVal
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller

/-!
# two_cost_first_best_expected

Topic: mechanism_design   Node: c88cdeb16c0a

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5.1

The expected first-best gains from trade for a two-cost seller S and a discrete buyer distribution B on a finite type ι, defined as the sum over i : ι of B.w i * two_cost_first_best_val S (B.v i).
-/

/-- The expected first-best gains from trade for a two-cost seller S and finite buyer distribution B. -/
noncomputable def two_cost_first_best_expected {ι : Type*} [Fintype ι]
    (S : TwoCostSeller) (B : FiniteBuyerDist ι) : ℝ := ∑ i, B.w i * two_cost_first_best_val S (B.v i)
