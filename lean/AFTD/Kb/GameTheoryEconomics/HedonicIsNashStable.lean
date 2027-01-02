import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HedonicDeviation
import AFTD.Kb.GameTheoryEconomics.HedonicUtility

/-!
# hedonic_is_nash_stable

Topic: general_equilibrium   Node: b55399e2a6f9

Provenance: formalization of a published result. Source: arXiv:2612.44645, Sec. 2

In a simple fractional hedonic game on a simple graph G over vertex type V, a partition p : Setoid V is Nash-stable (hedonic_is_nash_stable G p) if there does not exist any partition q : Setoid V and agent i : V such that hedonic_deviation p q i and hedonic_utility G p i < hedonic_utility G q i (that is, no agent can strictly increase their utility by deviating).
-/

/-- A partition is Nash-stable if it admits no strictly improving unilateral deviation. -/
def hedonic_is_nash_stable {V : Type*} (G : SimpleGraph V) (p : Setoid V) : Prop := ¬ ∃ (q : Setoid V) (i : V), hedonic_deviation p q i ∧ hedonic_utility G p i < hedonic_utility G q i
