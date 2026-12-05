import AFTD.Prelude

/-!
# mixed_cherry_mandatory_first_polynomial_cancel

Topic: algebra   Node: eef5cc874af6

Provenance: helper lemma. Branch-factor cancellation for an exceptional-distance obstruction related to arXiv:2612.02091v1, Conjecture 4.4.

The six compact mandatory-pair branch factors of the mixed-cherry example cancel as a polynomial identity over any commutative ring.
-/

theorem mixed_cherry_mandatory_first_polynomial_cancel {R : Type*} [CommRing R] (u z : R) :
    z*(z-1)*(u^4*z^3 + u^2*z + 1) + 2*u^2*z^3*(z-1) -
      z*(z-1)*(u^4*z^3 + u^2*z^2 + 1) -
      z*(z-1)*(u^2*z^2 + z - 1) -
      z*(z-1)*(u^2*z - z + 1) = 0 := by
  ring
