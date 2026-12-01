import AFTD.Prelude

/-!
# is_antipodal_spectrum

Topic: quantum   Node: c9588e9f87b4

Provenance: formalization of a published result. Source: arXiv:2611.37362, Section 1

A square complex matrix V has an antipodal spectrum if its characteristic polynomial satisfies det(t I - V) = det(-t I - V) for all t, or equivalently V.charpoly.comp (-X) = V.charpoly.
-/

/-- A complex square matrix has an antipodal spectrum if its characteristic polynomial is even. -/
def is_antipodal_spectrum {n : Type*} [DecidableEq n] [Fintype n] (V : Matrix n n ℂ) : Prop := V.charpoly.comp (-Polynomial.X) = V.charpoly
