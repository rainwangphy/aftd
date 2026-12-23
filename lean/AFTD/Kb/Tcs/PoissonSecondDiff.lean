import AFTD.Prelude

/-!
# poisson_second_diff

Topic: combinatorics   Node: 523021b5dd8e

Provenance: formalization of a published result. Source: arXiv:2612.33544

The function from ℕ to ℝ parameterized by a real number t, defined at 0 by Real.exp (-t), at 1 by Real.exp (-t) * t - 2 * Real.exp (-t), and at j + 2 (for j : ℕ) by Real.exp (-t) * t ^ (j + 2) / ((Nat.factorial (j + 2) : ℝ)) - 2 * (Real.exp (-t) * t ^ (j + 1) / ((Nat.factorial (j + 1) : ℝ))) + Real.exp (-t) * t ^ j / ((Nat.factorial j : ℝ)).
-/

/-- Second difference of Poisson probabilities with parameter t on ℕ. -/
noncomputable def poisson_second_diff (t : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-t)
  | 1 => Real.exp (-t) * t - 2 * Real.exp (-t)
  | j + 2 => Real.exp (-t) * t ^ (j + 2) / ((Nat.factorial (j + 2) : ℝ)) -
      2 * (Real.exp (-t) * t ^ (j + 1) / ((Nat.factorial (j + 1) : ℝ))) +
      Real.exp (-t) * t ^ j / ((Nat.factorial j : ℝ))
