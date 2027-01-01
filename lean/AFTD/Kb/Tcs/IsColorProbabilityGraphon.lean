import AFTD.Prelude
import AFTD.Kb.Tcs.IsGraphon

/-!
# is_color_probability_graphon

Topic: combinatorics   Node: eef13d7204d4

Provenance: formalization of a published result. Source: arXiv:2612.51107 Section 0 ("Graph limits and rainbow commonness")

A q-colour probability graphon is a family of q symmetric graphons on [0,1]^2 whose coordinate values at every point in the unit square sum to 1.
-/

/-- An m-colour probability graphon is a collection of m symmetric graphons summing to 1 everywhere on the unit square. -/
def is_color_probability_graphon (q : ℕ) (W : Fin q → ℝ → ℝ → ℝ) : Prop :=
  (∀ c, is_graphon (W c)) ∧
  ∀ x y, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
    ∑ c : Fin q, W c x y = 1
