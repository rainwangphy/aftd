import AFTD.Prelude
import AFTD.Kb.Tcs.PartialClassIsRealizable
import AFTD.Kb.Tcs.ClassificationErr
import AFTD.Kb.Tcs.LittlestoneDim

/-!
# has_randomized_littlestone_representation

Topic: learning   Node: 8527ed378eba

Provenance: formalization of a published result. Source: arXiv:1402.2224

A partial concept class H has a randomized Littlestone representation if there exist an integer d, a probability space (Ω, μ), and a family of total concept classes F_ω of Littlestone dimension at most d, such that for every distribution P realizable by H, the set of ω for which some f ∈ F_ω has classification error at most 1/4 is measurable with probability at least 3/4.
-/

/-- A partial concept class H has a randomized Littlestone representation if there exist d : ℕ, a probability space Ω, and total classes F_ω of Littlestone dimension at most d such that every realizable P is 1/4-approximated by some f in F_ω with probability at least 3/4. -/
def has_randomized_littlestone_representation {X : Type*} [MeasurableSpace X] (H : Set (X → Option Bool)) : Prop := ∃ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω) (_ : MeasureTheory.IsProbabilityMeasure μ)
    (F : Ω → Set (X → Bool)),
    (∀ ω, littlestone_dim (F ω) ≤ (d : ℕ∞)) ∧
    ∀ (P : MeasureTheory.Measure (X × Bool)) [MeasureTheory.IsProbabilityMeasure P],
      partial_class_is_realizable H P →
      let S := {ω : Ω | ∃ f ∈ F ω, classification_err P f ≤ 1 / 4}
      MeasurableSet S ∧ 3 / 4 ≤ (μ S).toReal
