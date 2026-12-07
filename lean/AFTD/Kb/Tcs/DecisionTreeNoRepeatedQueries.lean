import AFTD.Prelude
import AFTD.Kb.Tcs.DecisionTree

/-!
# DecisionTree.NoRepeatedQueries

Topic: complexity_basics   Node: a50362826512

Provenance: formalization of a published result. Source: arXiv:2612.04325, Lemma 4

A deterministic decision tree has no repeated queries if no variable is queried more than once along any root-to-leaf path.
-/

/-- Predicate that a decision tree queries each variable at most once along any root-to-leaf path. -/
def DecisionTree.NoRepeatedQueries {n : ℕ} (T : DecisionTree n) (queried : Finset (Fin n) := ∅) : Prop := match T with
  | .leaf _ => True
  | .branch i lo hi => i ∉ queried ∧ lo.NoRepeatedQueries (insert i queried) ∧ hi.NoRepeatedQueries (insert i queried)
