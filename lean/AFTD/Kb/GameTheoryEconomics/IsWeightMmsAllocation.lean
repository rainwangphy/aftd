import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood
import AFTD.Kb.GameTheoryEconomics.TwoTypeWeight
import AFTD.Kb.GameTheoryEconomics.TwoTypeDeficit
import AFTD.Kb.GameTheoryEconomics.TwoTypeBaseWeight

/-!
# IsWeightMmsAllocation

Topic: fair_division   Node: 147000070b3f

Provenance: helper lemma. step towards two_type_mms_allocation_iff

An allocation is a weight-W allocation with bounded deficit if every type-0 agent's bundle has base weight two_type_base_weight l and type-0 deficit at most 3, and every type-1 agent's bundle has base weight two_type_base_weight l and type-1 deficit at most 3.
-/

/-- An allocation every bundle of which has base weight W and deficit at most 3 for the type of the agent receiving it. -/
def IsWeightMmsAllocation (l n0 n1 : ℕ) (σ : TwoTypeAsymmetryGood l → Fin n0 ⊕ Fin n1) : Prop := (∀ i : Fin n0,
      (∑ g with σ g = Sum.inl i, two_type_weight l g) = two_type_base_weight l ∧
      (∑ g with σ g = Sum.inl i, two_type_deficit l 0 g) ≤ 3) ∧
    (∀ j : Fin n1,
      (∑ g with σ g = Sum.inr j, two_type_weight l g) = two_type_base_weight l ∧
      (∑ g with σ g = Sum.inr j, two_type_deficit l 1 g) ≤ 3)
