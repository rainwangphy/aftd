import AFTD.Prelude

/-!
# cube_roots_of_unity

Topic: combinatorics   Node: b80af84c6343

Provenance: formalization of a published result. Source: arXiv:2612.50041 Section 2

The finset of cube roots of unity in a finite commutative ring F with decidable equality: all elements a in F such that a ^ 3 = 1.
-/

/-- The finset of cube roots of unity in a finite commutative ring F. -/
def cube_roots_of_unity (F : Type*) [CommRing F] [Fintype F] [DecidableEq F] : Finset F := Finset.filter (fun a => a ^ 3 = 1) Finset.univ
