import AFTD.Prelude
import AFTD.Kb.Tcs.PartialClassIsRealizable
import AFTD.Kb.Tcs.ClassificationErr
import AFTD.Kb.Tcs.SampleDiffersAtMostOne
import AFTD.Kb.Tcs.IsNegligibleDecay

/-!
# is_approx_privately_pac_learnable

Topic: learning   Node: f535b168f67e

Provenance: formalization of a published result. Source: arXiv:1402.2224

A partial concept class H is approximately privately PAC learnable if there exist ε ∈ (0, 1], a negligible sequence δ(n) ≥ 0, and a randomized learner A mapping samples of size n to probability distributions over total hypotheses such that A is (ε, δ(n))-differentially private on neighboring samples differing in at most one entry, and for all α, β ∈ (0, 1), on sufficiently large samples drawn i.i.d. from any realizable distribution P, the expected probability of producing a hypothesis with error at most α is at least 1 - β.
-/

/-- Approximate private PAC learnability for a partial concept class H. -/
def is_approx_privately_pac_learnable {X : Type*} [MeasurableSpace X]
    (H : Set (X → Option Bool)) : Prop := ∃ (ε : ℝ) (_ : 0 < ε) (_ : ε ≤ 1) (δ : ℕ → ℝ) (_ : is_negligible_decay δ)
    (A : (n : ℕ) → (Fin n → X × Bool) → MeasureTheory.Measure (X → Bool))
    (_ : ∀ n S, MeasureTheory.IsProbabilityMeasure (A n S)),
    (∀ (n : ℕ) (S S' : Fin n → X × Bool),
      sample_differs_at_most_one S S' →
      ∀ (E : Set (X → Bool)), MeasurableSet E →
        (A n S E).toReal ≤ Real.exp ε * (A n S' E).toReal + δ n) ∧
    ∀ (α β : ℝ), 0 < α → α < 1 → 0 < β → β < 1 →
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ (P : MeasureTheory.Measure (X × Bool)) [MeasureTheory.IsProbabilityMeasure P],
        partial_class_is_realizable H P →
        1 - β ≤ ∫ S, (A n S {g : X → Bool | classification_err P g ≤ α}).toReal ∂(MeasureTheory.Measure.pi (fun (_ : Fin n) => P))
