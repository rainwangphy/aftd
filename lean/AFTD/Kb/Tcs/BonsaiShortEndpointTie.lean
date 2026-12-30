import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiTerminalEndpointTie

/-!
# bonsai_short_endpoint_tie

Topic: combinatorics   Node: b4d69408c6b9

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-3436 harvest of the smaller endpoint obstruction in IN-2536, experiments 80284–85 and 92640. Follows bonsai_terminal_endpoint_tie with a different initial pair.

For the two order-76 products of grafted forest forms shown, their difference is (y−x)x^64 times the given polynomial in any commutative ring. Over the integers the first and last nonzero rows of the quotient by y−x have x exponents 65 to 70 and 66 to 69 respectively. Both supports have mean 135/2. Row three has support from 64 to 70 with mean 67. Thus the endpoint rows alone can miss a discrepancy.
-/

open BonsaiFlip in
set_option maxHeartbeats 1700000 in
theorem bonsai_short_endpoint_tie {R : Type} [CommRing R] (x y : R) :
    let l := y+x-1
    let p := cap x y 1 l
    let h := cap x y 2 (l^2)
    let u := h * cap x y 3 (l*p)
    let w := l*p * cap x y 3 h
    let r := cap x y 3 (l*p) * cap x y 7 w
    let s := l * cap x y 3 h * cap x y 7 u
    let a := h * cap x y 28 (r * cap x y 15 (p*s))
    let b := p * cap x y 29 (s * cap x y 15 (h*r))
    let c := l * cap x y 3 (cap x y 2 p)
    let d := cap x y 4 (p^2)
    cap x y 37 (c*a) * cap x y 37 (d*b) - cap x y 37 (c*b) * cap x y 37 (d*a) =
      (y-x)*x^64*(
        y^2*(-2*x^6+9*x^5-16*x^4+14*x^3-6*x^2+x) +
        y^3*(3*x^6-17*x^5+38*x^4-43*x^3+26*x^2-8*x+1) +
        y^4*(6*x^5-25*x^4+41*x^3-33*x^2+13*x-2) +
        y^5*(-x^6+3*x^5-9*x^3+12*x^2-6*x+1) +
        y^6*(-x^5+3*x^4-3*x^3+x^2)) := by
  intro l p h u w r s a b c d
  have start : h - l*p = -x*(x-1)*(y-1) := by unfold h p l cap; ring
  have lower : h - x*p = y*l*(y-1) := by unfold h p l cap; ring
  have vw : c-d = -x*(x-1)*(y-1)*(y-x)*(x+y) := by unfold c d p l cap; ring
  have sw : u-w = (x-1)*x^3*(h-l*p) := by unfold u w cap; ring
  have sw' : h*r-p*s = -x^11*(x-1)^3*(y-1) := by
    calc
      _ = (x-1)*x^7*(u-w) := by unfold r s u w cap; ring
      _ = _ := by rw [sw,start]; ring
  have main : a-b = (x-1)*x^28*(h-x*p) + y*(x-1)*x^15*(h*r-p*s) := by
    unfold a b cap
    ring
  have det : ∀ f g j k : R, cap x y 37 (f*j)*cap x y 37 (g*k) -
      cap x y 37 (f*k)*cap x y 37 (g*j) = y*(x-1)*x^37*(f-g)*(j-k) := by
    intros
    unfold cap
    ring
  rw [det,vw,main,lower,sw']
  unfold l
  ring
