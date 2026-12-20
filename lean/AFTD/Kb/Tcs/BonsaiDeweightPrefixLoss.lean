import AFTD.Prelude

/-!
# bonsai_deweight_prefix_loss

Topic: combinatorics   Node: dee2cfa52f10

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2386, experiments 69910, 69914 and 69915. A counterexample to removing common-ancestor weights at the same precision.

Over every commutative ring the two displayed graft constructions give exactly the indicated unweighted and weighted differences. They encode two rooted trees of order twelve. Over the integers the first difference has degree eight in y and the second only five, so the unweighted data differ at deficit four while all weighted rows through deficit six agree.
-/

set_option maxHeartbeats 2200000 in
theorem bonsai_deweight_prefix_loss {R : Type} [CommRing R] (x y : R) :
    let graft := fun (s : ℕ) (p h : R) =>
      (y*p+(x-1)*x^s, y*p-x^s+h)
    let a := graft 0 1 0
    let b := graft 1 a.1 a.2
    let c := graft 2 b.1 b.2
    let d := graft 2 (a.1^2) (2*x*a.2)
    let e := graft 3 d.1 d.2
    let f := graft 4 (a.1*c.1) (x^3*a.2+x*c.2)
    let g := graft 8 (a.1^3*f.1) (3*x^7*a.2+x^3*f.2)
    let h := graft 8 (b.1^2*e.1) (2*x^6*b.2+x^4*e.2)
    let u := graft 11 (b.1*g.1) (x^9*b.2+x^2*g.2)
    let v := graft 11 (a.1^2*h.1) (2*x^10*a.2+x^2*h.2)
    u.1 - v.1 =
      (x^2-x^3)*y^8 + (-3*x^4+7*x^3-4*x^2)*y^7 +
      (-4*x^5+14*x^4-16*x^3+6*x^2)*y^6 +
      (-3*x^6+14*x^5-23*x^4+16*x^3-4*x^2)*y^5 +
      (-x^7+7*x^6-16*x^5+16*x^4-7*x^3+x^2)*y^4 +
      (x^7-4*x^6+6*x^5-4*x^4+x^3)*y^3 +
      (-x^10+2*x^9-x^8)*y^2 + (x^10-2*x^9+x^8)*y ∧
    u.2 - v.2 =
      (x^6-2*x^5+2*x^4)*y^5 + (2*x^7-7*x^6+9*x^5-5*x^4)*y^4 +
      (2*x^8-9*x^7+15*x^6-12*x^5+4*x^4)*y^3 +
      (-x^10+4*x^9-7*x^8+8*x^7-8*x^6+5*x^5-x^4)*y^2 +
      (-2*x^9+4*x^8-2*x^7)*y + x^10-2*x^9+x^8+x^7-x^6 := by
  dsimp
  constructor <;> ring
