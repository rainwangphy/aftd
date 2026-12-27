import AFTD.Prelude

/-!
# is_exchangeable_triple

Topic: online_algorithms   Node: 0dea4da40474

Provenance: formalization of a published result. Source: arXiv:2612.39816, Section 4, line 211

For a measurable space Ω, an implicit natural number m, a measure P on Ω, and three functions X, Y, Z : Ω → Fin m → ℝ, is_exchangeable_triple P X Y Z asserts that for every permutation σ : Equiv.Perm (Fin 3), the mapped vector fun ω i => ![X ω, Y ω, Z ω] (σ i) and the base vector fun ω i => ![X ω, Y ω, Z ω] i are identically distributed with respect to P and P (via ProbabilityTheory.IdentDistrib).
-/

/-- Predicate that three random vectors in Fin m → ℝ are exchangeable under measure P. -/
def is_exchangeable_triple {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (P : MeasureTheory.Measure Ω)
    (X Y Z : Ω → Fin m → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin 3),
    ProbabilityTheory.IdentDistrib (fun ω i => ![X ω, Y ω, Z ω] (σ i)) (fun ω i => ![X ω, Y ω, Z ω] i) P P
