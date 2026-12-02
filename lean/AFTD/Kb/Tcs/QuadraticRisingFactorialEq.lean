import AFTD.Prelude

/-!
# quadratic_rising_factorial_eq

Topic: combinatorics   Node: 6c8dfd231d5b

Provenance: formalization of a published result. Source: arXiv:2611.40205 Section 5.6

Given natural numbers x, y, and z : ℕ, quadratic_rising_factorial_eq x y z is the proposition that x = y + z * (z + 1).
-/

/-- The quadratic rising factorial difference equation x - y = z(z + 1) represented as x = y + z * (z + 1). -/
def quadratic_rising_factorial_eq (x y z : ℕ) : Prop :=
  x = y + z * (z + 1)
