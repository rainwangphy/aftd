import AFTD.Prelude

/-!
# bonsai_ordered_packet_coordinate_loss

Topic: combinatorics   Node: 0d5864548eab

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. Auxiliary tests for the terminal direction criterion. IN-2386, experiments 69818, 69819 and 69822.

For the displayed path and ordered side polynomials, the indicated differences factor as (y−x) times the two explicit expressions over every commutative ring. Over the integers the first quotient has even support size in every row and eight occupied columns, while adding its first two rows leaves three terms. In the second quotient the two lowest occupied columns are proportional. Thus neither the coordinate test alone nor uniqueness of the first column is necessary for the integer linear combination criterion.
-/

set_option maxHeartbeats 240000 in
theorem bonsai_ordered_packet_coordinate_loss {R : Type} [CommRing R] (x y : R) :
    let a := y^4*((y^3+(x-1)*(y^2+y*x+x^2)))^2 + (x-1)*x^6*(y^3+x*y^2+x^2*y+x^3)
    let b := (y+x-1) * (y^9+(x-1)*(y^8+y^7*x+y^6*x^2+y^5*x^3+y^4*x^4+y^3*x^5+y^2*x^6+y*x^7+x^8))
    let q := x^7+2*x^6*y+3*x^5*y^2+4*x^4*y^3+4*x^3*y^4+3*x^2*y^5+x*y^6
    let v := y*((y^2+(x-1)*(y+x)))^2+(x-1)*x^4
    let w := (y+x-1) * (y^4+(x-1)*(y^3+y^2*x+y*x^2+x^3))
    let z := fun (u t : R) => t*(x^6 + y*(y*u+(x-1)*x^5))
    (y+1)*(a-b) = (y-x)*(x-1)*(y^2-1)*q ∧
    z v w - z w v = -(y-x)*x^6*(y-1)*
      (y^2-2*y^2*x+(y^2-y-1)*x^2+(y+1)*x^3) := by
  dsimp
  constructor <;> ring
