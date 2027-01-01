import AFTD.Prelude

/-!
# is_prob_graphon

Topic: combinatorics   Node: 2b870ae2ffa2

Provenance: formalization of a published result. Source: arXiv:2612.51107:254

A q-colour probability graphon is a measurable map W from [0, 1]^2 to the probability simplex on Fin q that is almost everywhere symmetric on [0, 1]^2.
-/

/-- A q-colour probability graphon on the unit square. -/
def is_prob_graphon (q : ℕ) (W : ℝ → ℝ → Fin q → ℝ) : Prop := (∀ x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → W x y ∈ stdSimplex ℝ (Fin q)) ∧
  Measurable (Function.uncurry W) ∧
  ∀ᵐ (p : ℝ × ℝ) ∂(MeasureTheory.volume.restrict (Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) 1)),
    W p.1 p.2 = W p.2 p.1
