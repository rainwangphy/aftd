import AFTD.Prelude

/-!
# partial_class_is_realizable

Topic: learning   Node: 046824ca02b1

Provenance: formalization of a published result. Source: arXiv:2407.07765

A distribution P on X × Bool is realizable by a partial concept class H if some h ∈ H satisfies h(x) = some y for P-almost every (x, y).
-/

/-- A distribution P on X × Bool is realizable by a partial concept class H if some h ∈ H satisfies h(x) = some y for P-almost every (x,y). -/
def partial_class_is_realizable {X : Type*} [MeasurableSpace X] (H : Set (X → Option Bool)) (P : MeasureTheory.Measure (X × Bool)) : Prop := ∃ h ∈ H, ∀ᵐ p : X × Bool ∂P, h p.1 = some p.2
