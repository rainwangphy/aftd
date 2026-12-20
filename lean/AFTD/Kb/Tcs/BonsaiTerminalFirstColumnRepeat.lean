import AFTD.Prelude

/-!
# bonsai_terminal_first_column_repeat

Topic: combinatorics   Node: c72971a291ab

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69853 and 69870. Auxiliary counterexample to the least-column shortcut for bonsai_terminal_packet_degree_gcd.

Compare two order-18 forests built from the indicated sample polynomials. Let l, p and t be paths of orders one, two and four. Exchange a rooted pair of two-paths v with the forest w of paths of lengths one and four between two sites a and b. Their difference factors over any commutative ring as (y−x) times the displayed polynomial. In particular the least occupied column of the quotient over the integers, at exponent eight, recurs at exponent ten.
-/

set_option maxHeartbeats 850000 in
theorem bonsai_terminal_first_column_repeat {R : Type} [CommRing R] (x y : R) :
    let l := y+x-1
    let p := y*l+(x-1)*x
    let t := y^2*p+(x-1)*x^2*(y+x)
    let v := y*p^2+(x-1)*x^4
    let w := l*t
    let a := fun z => y*p*z+(x-1)*x^7
    let b := fun z => y^3*l^2*z+(x-1)*x^7*(y^2+y*x+x^2)
    a v*b w - a w*b v = (y-x)*(
      (x^8+x^10)*y^4*(y-1)^2 +
      x^9*(y^3-4*y^4+5*y^5-2*y^6) +
      x^11*(3*y^2-10*y^3+10*y^4-3*y^5) +
      x^12*(y-10*y^2+19*y^3-12*y^4+2*y^5) +
      x^13*(-3*y+12*y^2-13*y^3+4*y^4) +
      x^14*(3*y-6*y^2+3*y^3) + x^15*(y^2-y)) := by
  intro l p t v w a b
  have e : a v*b w - a w*b v =
      (v-w) * ((y*p)*((x-1)*x^7*(y^2+y*x+x^2)) - (y^3*l^2)*((x-1)*x^7)) := by
    unfold a b
    ring
  rw [e]
  unfold v w t p l
  ring
