import AFTD.Prelude
import AFTD.Kb.Tcs.ChowKnotB

/-!
# chow_polygonal_p

Topic: combinatorics   Node: ad2aef2c6bec

Provenance: formalization of a published result. Source: scout/2612-30196-thirty-conjectures-in-boolean-function-analysis.md:327

The function chow_polygonal_p : ℝ → ℝ defined piecewise: if x ≤ 0 then 0; else if 1 ≤ x then 1; otherwise the supremum (sSup) over k : ℕ of s_j * x - 1 / (2 * k + 3), where j = 2 * k + 1, b_j = chow_knot_b j, and s_j = 2 * (j + 1) / (j * (j + 2) * b_j).
-/

/-- The Chow polygonal test function P on [0, 1] interpolating between knots (b_j, 1/j). -/
noncomputable def chow_polygonal_p (x : ℝ) : ℝ := if x ≤ 0 then 0
  else if 1 ≤ x then 1
  else sSup (Set.range (fun (k : ℕ) =>
    let j := 2 * k + 1
    let bj := chow_knot_b j
    let sj := 2 * (j + 1 : ℝ) / ((j : ℝ) * (j + 2 : ℝ) * bj)
    sj * x - 1 / (2 * (k : ℝ) + 3)))
