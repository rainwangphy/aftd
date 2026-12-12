import AFTD.Prelude

/-!
# lu_homog_poly_rho

Topic: graphs   Node: 90fc80e223ef

Provenance: formalization of a published result. Source: arXiv:2612.15984 Section 2, Eq. (5)-(7)

For a commutative ring R, integer s, and list l over R, lu_homog_poly_rho s l is the homogeneous polynomial of degree |l| - 2s obtained by summing products of remaining elements after deleting s disjoint adjacent pairs, defined recursively: 1 if l is empty and s = 0 else 0; x if l = [x] and s = 0 else 0; and rho (s-1) rest + x * rho s (y :: rest) for l = x :: y :: rest.
-/

/-- Homogeneous polynomial rho_s on sequences over a commutative ring -/
def lu_homog_poly_rho {R : Type*} [CommRing R] (s : ℤ) : List R → R
  | [] => if s = 0 then 1 else 0
  | [x] => if s = 0 then x else 0
  | x :: y :: rest => lu_homog_poly_rho (s - 1) rest + x * lu_homog_poly_rho s (y :: rest)
termination_by l => l.length
