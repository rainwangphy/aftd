import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ManyToManyMatching

/-!
# firmUnanimousLe

Topic: matching_markets   Node: 43122fe015d8

Provenance: formalization of a published result. Source: arXiv:2612.05955 Section 2

Under the firms' unanimous weak order firmUnanimousLe R_F μ μ', matching μ is weakly dominated by μ' if and only if for every firm f : F, R_F f (μ'.firm f) (μ.firm f) holds.
-/

/-- The unanimous weak order for firms. -/
def firmUnanimousLe {F W : Type*} [DecidableEq F] [DecidableEq W]
    (R_F : F → Finset W → Finset W → Prop)
    (μ μ' : ManyToManyMatching F W) : Prop :=
  ∀ f : F, R_F f (μ'.firm f) (μ.firm f)
