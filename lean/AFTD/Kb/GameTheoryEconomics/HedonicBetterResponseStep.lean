import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HedonicDeviation
import AFTD.Kb.GameTheoryEconomics.HedonicUtility

/-!
# hedonic_better_response_step

Topic: general_equilibrium   Node: dfb5f41c1444

Provenance: formalization of a published result. Source: arXiv:2612.44645, Sec. 2

In a simple fractional hedonic game on a simple graph G over vertex type V, hedonic_better_response_step G p q asserts that partition q is obtained from partition p by a unilateral deviation of some agent i (hedonic_deviation p q i) such that agent i's utility strictly increases, hedonic_utility G p i < hedonic_utility G q i.
-/

/-- A better-response step from partition p to partition q by an improving unilateral deviation. -/
def hedonic_better_response_step {V : Type*} (G : SimpleGraph V) (p q : Setoid V) : Prop := ∃ i : V, hedonic_deviation p q i ∧ hedonic_utility G p i < hedonic_utility G q i
