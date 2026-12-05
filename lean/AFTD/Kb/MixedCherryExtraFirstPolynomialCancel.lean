import AFTD.Prelude

/-!
# mixed_cherry_extra_first_polynomial_cancel

Topic: algebra   Node: d563d023a2d3

Provenance: helper lemma. Branch-factor cancellation for an exceptional-distance obstruction related to arXiv:2612.02091v1, Conjecture 4.4.

The compact nearest-anchor branch factors of the mixed-cherry example cancel as a polynomial identity over any commutative ring.
-/

theorem mixed_cherry_extra_first_polynomial_cancel {R : Type*} [CommRing R] (u z : R) :
    let v := 1 + z * (u - 1)
    let b := 1 + z * (u^2 * v - 1)
    let c := 1 + z * (u * v - 1)
    let d := 1 + z * (u * c - 1)
    let e := 1 + z * (u^2 * d - 1)
    let f := 1 + z * (u * b - 1)
    b*c - e - v*f + (1 + z*(u*f-1)) = 0 := by
  dsimp
  ring
