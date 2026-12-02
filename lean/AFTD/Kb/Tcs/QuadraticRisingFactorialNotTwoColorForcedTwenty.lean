import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorForced
import AFTD.Kb.Tcs.QuadraticRisingFactorialEq

/-!
# quadratic_rising_factorial_not_two_color_forced_twenty

Topic: combinatorics   Node: 3c6709164249

Provenance: formalization of a published result. Source: arXiv:2611.40205 Section 5.6

The proposition two_color_forced quadratic_rising_factorial_eq 20 does not hold; that is, there exists a 2-coloring of Finset.Icc 1 20 with no monochromatic solution to quadratic_rising_factorial_eq.
-/

/-- The 2-coloring of `Finset.Icc 1 20` given by `11001100000000110011`. -/
def quadratic_rising_factorial_not_two_color_forced_twenty_color :
    ↥(Finset.Icc 1 20) → Fin 2 :=
  fun n => if (n:ℕ) ∈ ({1, 2, 5, 6, 15, 16, 19, 20} : Finset ℕ) then 1 else 0

/-- This coloring has no monochromatic solution of `x = y + z * (z + 1)` in `Finset.Icc 1 20`. -/
theorem quadratic_rising_factorial_not_two_color_forced_twenty_avoid :
    ∀ x y z : ↥(Finset.Icc 1 20),
      ¬ ((x:ℕ) = (y:ℕ) + (z:ℕ) * ((z:ℕ)+1) ∧
          quadratic_rising_factorial_not_two_color_forced_twenty_color x =
            quadratic_rising_factorial_not_two_color_forced_twenty_color y ∧
          quadratic_rising_factorial_not_two_color_forced_twenty_color y =
            quadratic_rising_factorial_not_two_color_forced_twenty_color z) := by
  decide

/-- There is an avoiding 2-coloring of [20] for x - y = z(z + 1). -/
theorem quadratic_rising_factorial_not_two_color_forced_twenty :
    ¬ two_color_forced quadratic_rising_factorial_eq 20 := by
  intro h
  obtain ⟨x, y, z, hE, hxy, hyz⟩ :=
    h quadratic_rising_factorial_not_two_color_forced_twenty_color
  exact quadratic_rising_factorial_not_two_color_forced_twenty_avoid x y z ⟨hE, hxy, hyz⟩
