import AFTD.Prelude

/-!
# triangle_product_asymptotic_formula

Topic: graphs   Node: a3efcc19dc16

Provenance: formalization of a published result. Source: arXiv:2512.24864

For a natural number m, triangle_product_asymptotic_formula m is defined as ((3 * m)! : ℝ) * (7 : ℝ) ^ (m * (m - 1) / 2) / ((6 : ℝ) ^ m * (m! : ℝ)).
-/

/-- The asymptotic formula (3m)! * 7^(m(m-1)/2) / (6^m * m!) for the number of nonprime factorable graphs on 3m vertices. -/
noncomputable def triangle_product_asymptotic_formula (m : ℕ) : ℝ := ((3 * m).factorial : ℝ) * (7 : ℝ) ^ (m * (m - 1) / 2) / ((6 : ℝ) ^ m * (m.factorial : ℝ))
