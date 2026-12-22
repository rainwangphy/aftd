import AFTD.Prelude

/-!
# is_finitely_supported_positive_mean_one

Topic: quantum_mechanics   Node: 419084c0c1c9

Provenance: original. Related work: arXiv:2612.01750

For an arbitrary measure ν on ℝ, is_finitely_supported_positive_mean_one ν asserts that ν is a probability measure (MeasureTheory.IsProbabilityMeasure ν), there exists a finite set S : Finset ℝ of strictly positive real numbers (∀ y ∈ S, 0 < y) with ν (S : Set ℝ) = 1, and the Bochner integral ∫ y, y ∂ν equals 1.
-/

/-- A probability measure on ℝ with finite support contained in (0, ∞) and mean one. -/
def is_finitely_supported_positive_mean_one (ν : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure ν ∧
  (∃ S : Finset ℝ, (∀ y ∈ S, 0 < y) ∧ ν (S : Set ℝ) = 1) ∧
  ∫ y, y ∂ν = 1
