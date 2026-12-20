import AFTD.Prelude

/-!
# is_rational_power_series

Topic: combinatorics   Node: 3e21697629da

Provenance: formalization of a published result. Source: arXiv:2612.26975

A formal power series f in PowerSeries R over a commutative ring R is rational if there exist polynomials P, Q in Polynomial R with Q ≠ 0 such that (Polynomial.toPowerSeries Q) * f = Polynomial.toPowerSeries P.
-/

/-- A power series is rational if it is the quotient of two polynomials with nonzero denominator. -/
def is_rational_power_series {R : Type*} [CommRing R] (f : PowerSeries R) : Prop := ∃ P Q : Polynomial R, Q ≠ 0 ∧ Polynomial.toPowerSeries Q * f = Polynomial.toPowerSeries P
