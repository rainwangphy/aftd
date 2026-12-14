import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.EqualityTreeEval
import AFTD.Kb.Tcs.IsMajorityBall
import AFTD.Kb.Tcs.HasMajority

/-!
# isCorrectMajorityAlgorithm

Topic: algorithms   Node: 867f17ba7b02

Provenance: formalization of a published result. Source: arXiv:2612.09448, Section 1

A comparison decision tree T is a correct majority algorithm on Fin n if for every coloring chi with an unrestricted number of colors, equality evaluation of T on chi outputs some v with isMajorityBall chi v when some majority exists, and outputs none when no majority color exists.
-/

/-- Correctness of a comparison decision tree for majority finding under equality comparisons and unrestricted colors. -/
def isCorrectMajorityAlgorithm {n : ℕ} (T : ComparisonDecisionTree n (Option (Fin n))) : Prop := ∀ (C : Type) [DecidableEq C] (χ : Fin n → C),
    match equalityTreeEval T χ with
    | some v => isMajorityBall χ v
    | none => ¬ hasMajority χ
