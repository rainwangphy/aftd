import AFTD.Prelude

/-!
# bonsai_side_ratio_precision_loss

Topic: combinatorics   Node: af7e82eab904

Provenance: helper lemma. OP-3598, arXiv:2612.18870 Conjecture 6.9 via Corollary 7.7. IN-2280. Experiments 67507, 67511 and 67512. Exact cancellation obstructing the S+h−1 precision estimate for the local side ratio in lean/AFTD/Scratch/In2280/Poles.md.

Over any commutative ring, with scalar x and variable u, use the displayed product polynomials p and q of the two lists of side forests with sizes (6,2), and the displayed numerators m and n for the ordered ratios. The explicit polynomials P,Q in the statement satisfy P(0)=x−1, Q(0)=−x²(x−1), p−q=uP(u), and mq−np=u^11 Q(u) for all u. With x an indeterminate over the integers, these identities give order one for the product difference and order eleven for the difference after clearing the ratio denominators.
-/

set_option maxHeartbeats 6000000 in
theorem bonsai_side_ratio_precision_loss {R : Type} [CommRing R] (x : R) :
    let P := fun u : R => (x-1)*(u*x-1)*(-u^6*x^2+2*u^6*x-u^6+u^5*x^3-4*u^5*x^2+
    5*u^5*x-2*u^5+u^4*x^3-6*u^4*x^2+8*u^4*x-3*u^4+u^3*x^3-5*u^3*x^2+
    9*u^3*x-4*u^3-3*u^2*x^2+7*u^2*x-4*u^2+3*u*x-3*u-1)
    let Q := fun u : R => -x*(u+1)*(x-1)*(u*x-1)*(-u^4*x^2+2*u^4*x-u^4+u^3*x^4-
    2*u^3*x^3+2*u^3*x-u^3-3*u^2*x^3+4*u^2*x^2-u^2+3*u*x^2-2*u*x-x)
    P 0 = x-1 ∧ Q 0 = -x^2*(x-1) ∧ ∀ u : R,
      let v := 1-x
      let leaf := 1+v*u
      let path := leaf+v*u^2
      let a := path*(leaf^2+v*u^3+v*u^4)
      let b := leaf*(leaf*(path+v*u^3)+v*u^5)
      let p := a*path
      let q := b*leaf^2
      let m := (1-u*x)*u^6*path + u*x*u^8
      let n := (1-u*x)*u^6*leaf^2 + u*x*u^8
      p-q = u*P u ∧ m*q-n*p = u^11*Q u := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · ring
  · ring
  intro u
  constructor <;> ring
