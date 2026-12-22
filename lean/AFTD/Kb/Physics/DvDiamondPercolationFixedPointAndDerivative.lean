import AFTD.Prelude

/-!
# dv_diamond_percolation_fixed_point_and_derivative

Topic: quantum_mechanics   Node: 6f24ae056e03

Provenance: original. Related work: arXiv:2612.01750

Let p = (Real.sqrt 5 - 1) / 2 and m = 4 * p ^ 2 as real numbers. Then 2 * p ^ 2 - p ^ 4 = p and 4 * p - 4 * p ^ 3 = m.
-/

/-- Fixed point and multiplier derivative of the diamond hierarchical bond percolation polynomial at the golden ratio critical density. -/
theorem dv_diamond_percolation_fixed_point_and_derivative :
    let p : ℝ := (Real.sqrt 5 - 1) / 2
    let m : ℝ := 4 * p ^ 2
    (2 * p ^ 2 - p ^ 4 = p) ∧ (4 * p - 4 * p ^ 3 = m) := by
  intro p m
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp : p ^ 2 + p - 1 = 0 := by
    dsimp [p]
    linear_combination (1 / 4 : ℝ) * h5
  constructor
  · linear_combination (p - p ^ 2) * hp
  · dsimp [m]
    linear_combination (-4 * p) * hp
