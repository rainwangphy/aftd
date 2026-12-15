import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# IsProphetUtility

Topic: online_algorithms   Node: 86842ec0cbd4

Provenance: formalization of a published result. Source: arXiv:2612.18802, Sec. 1.1

A utility function is a monotone nondecreasing function from NNReal to NNReal satisfying u(0) = 0 and strictly positive somewhere.
-/

/-- A nondecreasing utility function with u(0) = 0 and strictly positive at some point. -/
def IsProphetUtility (u : NNReal → NNReal) : Prop := Monotone u ∧ u 0 = 0 ∧ ∃ x, 0 < u x
