import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TwoTypeAsymmetryGood
import AFTD.Kb.GameTheoryEconomics.TwoTypeValuation
import AFTD.Kb.GameTheoryEconomics.TwoTypeMmsValue

/-!
# IsMmsAllocation

Topic: fair_division   Node: f531f2820ebd

Provenance: formalization of a published result. Source: arXiv:2612.06238, Definition 2.4 and Section 2.2

The predicate asserting that an allocation σ : TwoTypeAsymmetryGood l → Fin n0 ⊕ Fin n1 is an MMS allocation: every agent i : Fin n0 receives a bundle of goods whose total valuation under type 0 is at least two_type_mms_value l, and every agent j : Fin n1 receives a bundle whose total valuation under type 1 is at least two_type_mms_value l.
-/

/-- Predicate for an allocation to be an MMS allocation in the two-type instance. -/
def IsMmsAllocation (l : ℕ) (n0 n1 : ℕ) (σ : TwoTypeAsymmetryGood l → Fin n0 ⊕ Fin n1) : Prop :=
  (∀ i : Fin n0, two_type_mms_value l ≤
    ∑ g : TwoTypeAsymmetryGood l with σ g = Sum.inl i, two_type_valuation l 0 g) ∧
  (∀ j : Fin n1, two_type_mms_value l ≤
    ∑ g : TwoTypeAsymmetryGood l with σ g = Sum.inr j, two_type_valuation l 1 g)
