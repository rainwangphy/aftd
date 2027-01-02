import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.IsEfficient
import AFTD.Kb.GameTheoryEconomics.IsStrategyproof
import AFTD.Kb.GameTheoryEconomics.IsDecisiveCoalition

/-!
# admits_decisive_coalition_le

Topic: social_choice   Node: d7fce8963f0e

Provenance: formalization of a published result. Source: arXiv:2612.47219, Remark 5

An integer k is an upper bound on decisive coalition size if for every finite set of alternatives with at least 5 alternatives and every finite electorate, every responsively efficient and Kelly-strategyproof social choice function admits a decisive coalition of at most k voters.
-/

/-- Every efficient and Kelly-strategyproof social choice function on at least 5 alternatives admits a decisive coalition of at most k voters. -/
def admits_decisive_coalition_le (k : ℕ) : Prop :=
  ∀ (n m : ℕ) (_hm : 5 ≤ m) (f : SocialChoiceFunction (Fin n) (Fin m)),
    is_efficient f → is_strategyproof f →
      ∃ J : Finset (Fin n), J.card ≤ k ∧ is_decisive_coalition f J
