import AFTD.Prelude

/-!
# rhombus_caging_condition

Topic: condensed_matter   Node: cb9ef46ef7fc

Provenance: formalization of a published result. Source: arXiv:2411.35842

The parameter condition for the rhombus chain that x * y is nonzero and either (i) y^2 = 2 x^2 and sin^2(h/2) = 3/4, or (ii) 9 y^2 = 2 x^2 and sin^2(h/2) = 11/12, where h = sqrt(x^2 + y^2).
-/

/-- The complete caging parameter condition for the uniform spin-orbit rhombus chain. -/
def rhombus_caging_condition (x y : ℝ) : Prop :=
  let h := Real.sqrt (x^2 + y^2)
  x * y ≠ 0 ∧
    ((y^2 = 2 * x^2 ∧ Real.sin (h / 2) ^ 2 = 3 / 4) ∨
     (9 * y^2 = 2 * x^2 ∧ Real.sin (h / 2) ^ 2 = 11 / 12))
