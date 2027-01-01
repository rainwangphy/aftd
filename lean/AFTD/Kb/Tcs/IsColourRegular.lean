import AFTD.Prelude
import AFTD.Kb.Tcs.ProbGraphonDegree

/-!
# is_colour_regular

Topic: combinatorics   Node: 96392ad1f8c7

Provenance: formalization of a published result. Source: arXiv:2612.51107:269

A q-colour probability graphon W is colour-regular if for every colour i in Fin q, the colour degree prob_graphon_degree W i x equals 1 / (q : ℝ) almost everywhere with respect to the Lebesgue measure on the unit interval [0, 1].
-/

/-- A q-colour probability graphon is colour-regular if all colour degrees equal 1/q almost everywhere on [0, 1]. -/
def is_colour_regular {q : ℕ} (W : ℝ → ℝ → Fin q → ℝ) : Prop := ∀ i : Fin q, ∀ᵐ (x : ℝ) ∂MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1),
    prob_graphon_degree W i x = 1 / (q : ℝ)
