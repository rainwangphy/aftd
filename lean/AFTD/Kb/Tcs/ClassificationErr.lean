import AFTD.Prelude

/-!
# classification_err

Topic: learning   Node: ca897fdeedc6

Provenance: formalization of a published result. Source: arXiv:2407.07765

The classification error classification_err P g of a total hypothesis g : X → Bool with respect to a measure P on X × Bool is the real number (P {p : X × Bool | g p.1 ≠ p.2}).toReal.
-/

/-- The classification error of a total hypothesis g : X → Bool with respect to a measure P on X × Bool, returned as a real number via ENNReal.toReal. -/
noncomputable def classification_err {X : Type*} [MeasurableSpace X] (P : MeasureTheory.Measure (X × Bool)) (g : X → Bool) : ℝ := (P {p : X × Bool | g p.1 ≠ p.2}).toReal
