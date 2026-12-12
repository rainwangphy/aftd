import AFTD.Prelude
import AFTD.Kb.Tcs.LuHomogPolyRho

/-!
# lu_shift_poly_tau

Topic: graphs   Node: 2c75f5f7b20d

Provenance: formalization of a published result. Source: arXiv:2612.15984 Section 3.1

For a commutative ring R, integer j, and list l over R, lu_shift_poly_tau j l is defined as lu_homog_poly_rho j l + lu_homog_poly_rho (j - 1) l.tail.dropLast.
-/

/-- Shift-invariant polynomial tau_j on sequences over a commutative ring -/
def lu_shift_poly_tau {R : Type*} [CommRing R] (j : ℤ) (l : List R) : R := lu_homog_poly_rho j l + lu_homog_poly_rho (j - 1) l.tail.dropLast
