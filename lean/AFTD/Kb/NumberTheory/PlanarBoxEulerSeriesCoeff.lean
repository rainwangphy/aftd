import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarBoxTriangleMergerCount
import AFTD.Kb.NumberTheory.PlanarBoxEulerTriangles

/-!
# planar_box_euler_series_coeff

Topic: elementary_number_theory   Node: 0d3ad53d6e65

Provenance: formalization of a published result. Source: arXiv:2610.16562

Given natural numbers m, s, and an integer d, planar_box_euler_series_coeff m d s is defined as (if d = 2 * (m : ℤ) ∧ s = 3 then Nat.totient m else 0) plus the sum over ab ∈ planar_box_euler_triangles m of planar_box_triangle_merger_count m ab.1 ab.2 d s.
-/

/-- The Euler product series coefficient [x^d y^s] predicting the orbit count. -/
noncomputable def planar_box_euler_series_coeff (m : ℕ) (d : ℤ) (s : ℕ) : ℕ :=
  (if d = 2 * (m : ℤ) ∧ s = 3 then Nat.totient m else 0) +
  ∑ ab ∈ planar_box_euler_triangles m, planar_box_triangle_merger_count m ab.1 ab.2 d s
