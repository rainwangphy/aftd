import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoCostGftRealized
import AFTD.Kb.GameTheoryEconomics.FiniteBuyerDist
import AFTD.Kb.GameTheoryEconomics.TwoCostSeller

/-!
# two_cost_gft_expected

Topic: mechanism_design   Node: 4447c7714440

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Section 5.1

The expected gains from trade for a two-cost seller S, a discrete buyer distribution B on a finite type ι, and an offer profile o : ι → Option ℝ, defined as the sum over i : ι of B.w i * two_cost_gft_realized S (B.v i) (o i).
-/

/-- The expected gains from trade for a two-cost seller S, finite buyer distribution B, and buyer offer strategy o. -/
noncomputable def two_cost_gft_expected {ι : Type*} [Fintype ι]
    (S : TwoCostSeller) (B : FiniteBuyerDist ι) (o : ι → Option ℝ) : ℝ := ∑ i, B.w i * two_cost_gft_realized S (B.v i) (o i)
