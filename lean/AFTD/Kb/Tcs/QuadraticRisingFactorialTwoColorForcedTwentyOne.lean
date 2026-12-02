import AFTD.Prelude
import AFTD.Kb.Tcs.TwoColorForced
import AFTD.Kb.Tcs.QuadraticRisingFactorialEq

/-!
# quadratic_rising_factorial_two_color_forced_twenty_one

Topic: combinatorics   Node: 8650b8322d75

Provenance: formalization of a published result. Source: arXiv:2611.40205 Section 5.6

The proposition two_color_forced quadratic_rising_factorial_eq 21 holds; that is, every 2-coloring of Finset.Icc 1 21 contains a monochromatic solution to quadratic_rising_factorial_eq.
-/

/-- Every 2-coloring of [21] has a monochromatic solution to x - y = z(z + 1). -/
theorem quadratic_rising_factorial_two_color_forced_twenty_one :
    two_color_forced quadratic_rising_factorial_eq 21 := by
  intro χ
  by_contra hcon
  push Not at hcon
  let p1 : ↥(Finset.Icc 1 21) := ⟨1, by decide⟩
  let p2 : ↥(Finset.Icc 1 21) := ⟨2, by decide⟩
  let p3 : ↥(Finset.Icc 1 21) := ⟨3, by decide⟩
  let p7 : ↥(Finset.Icc 1 21) := ⟨7, by decide⟩
  let p9 : ↥(Finset.Icc 1 21) := ⟨9, by decide⟩
  let p13 : ↥(Finset.Icc 1 21) := ⟨13, by decide⟩
  let p15 : ↥(Finset.Icc 1 21) := ⟨15, by decide⟩
  let p21 : ↥(Finset.Icc 1 21) := ⟨21, by decide⟩
  have i311 : χ p3 ≠ χ p1 := fun h => (hcon p3 p1 p1 (by unfold quadratic_rising_factorial_eq; decide) h) rfl
  have i1533 : χ p15 ≠ χ p3 := fun h => (hcon p15 p3 p3 (by unfold quadratic_rising_factorial_eq; decide) h) rfl
  have i712 : χ p7 = χ p1 → χ p1 ≠ χ p2 := fun h => hcon p7 p1 p2 (by unfold quadratic_rising_factorial_eq; decide) h
  have i932 : χ p9 = χ p3 → χ p3 ≠ χ p2 := fun h => hcon p9 p3 p2 (by unfold quadratic_rising_factorial_eq; decide) h
  have i971 : χ p9 = χ p7 → χ p7 ≠ χ p1 := fun h => hcon p9 p7 p1 (by unfold quadratic_rising_factorial_eq; decide) h
  have i1372 : χ p13 = χ p7 → χ p7 ≠ χ p2 := fun h => hcon p13 p7 p2 (by unfold quadratic_rising_factorial_eq; decide) h
  have i1592 : χ p15 = χ p9 → χ p9 ≠ χ p2 := fun h => hcon p15 p9 p2 (by unfold quadratic_rising_factorial_eq; decide) h
  have i15131 : χ p15 = χ p13 → χ p13 ≠ χ p1 := fun h => hcon p15 p13 p1 (by unfold quadratic_rising_factorial_eq; decide) h
  have i2193 : χ p21 = χ p9 → χ p9 ≠ χ p3 := fun h => hcon p21 p9 p3 (by unfold quadratic_rising_factorial_eq; decide) h
  have i21152 : χ p21 = χ p15 → χ p15 ≠ χ p2 := fun h => hcon p21 p15 p2 (by unfold quadratic_rising_factorial_eq; decide) h
  have n1 : (χ p1 : ℕ) < 2 := (χ p1).isLt
  have n2 : (χ p2 : ℕ) < 2 := (χ p2).isLt
  have n3 : (χ p3 : ℕ) < 2 := (χ p3).isLt
  have n7 : (χ p7 : ℕ) < 2 := (χ p7).isLt
  have n9 : (χ p9 : ℕ) < 2 := (χ p9).isLt
  have n13 : (χ p13 : ℕ) < 2 := (χ p13).isLt
  have n15 : (χ p15 : ℕ) < 2 := (χ p15).isLt
  have n21 : (χ p21 : ℕ) < 2 := (χ p21).isLt
  have j311 : (χ p3 : ℕ) ≠ (χ p1 : ℕ) := fun h => i311 (Fin.ext h)
  have j1533 : (χ p15 : ℕ) ≠ (χ p3 : ℕ) := fun h => i1533 (Fin.ext h)
  have j712 : (χ p7 : ℕ) = (χ p1 : ℕ) → (χ p1 : ℕ) ≠ (χ p2 : ℕ) :=
    fun h hh => i712 (Fin.ext h) (Fin.ext hh)
  have j932 : (χ p9 : ℕ) = (χ p3 : ℕ) → (χ p3 : ℕ) ≠ (χ p2 : ℕ) :=
    fun h hh => i932 (Fin.ext h) (Fin.ext hh)
  have j971 : (χ p9 : ℕ) = (χ p7 : ℕ) → (χ p7 : ℕ) ≠ (χ p1 : ℕ) :=
    fun h hh => i971 (Fin.ext h) (Fin.ext hh)
  have j1372 : (χ p13 : ℕ) = (χ p7 : ℕ) → (χ p7 : ℕ) ≠ (χ p2 : ℕ) :=
    fun h hh => i1372 (Fin.ext h) (Fin.ext hh)
  have j1592 : (χ p15 : ℕ) = (χ p9 : ℕ) → (χ p9 : ℕ) ≠ (χ p2 : ℕ) :=
    fun h hh => i1592 (Fin.ext h) (Fin.ext hh)
  have j15131 : (χ p15 : ℕ) = (χ p13 : ℕ) → (χ p13 : ℕ) ≠ (χ p1 : ℕ) :=
    fun h hh => i15131 (Fin.ext h) (Fin.ext hh)
  have j2193 : (χ p21 : ℕ) = (χ p9 : ℕ) → (χ p9 : ℕ) ≠ (χ p3 : ℕ) :=
    fun h hh => i2193 (Fin.ext h) (Fin.ext hh)
  have j21152 : (χ p21 : ℕ) = (χ p15 : ℕ) → (χ p15 : ℕ) ≠ (χ p2 : ℕ) :=
    fun h hh => i21152 (Fin.ext h) (Fin.ext hh)
  omega
