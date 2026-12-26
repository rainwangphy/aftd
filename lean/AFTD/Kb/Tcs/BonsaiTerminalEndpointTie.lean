import AFTD.Prelude

/-!
# bonsai_terminal_endpoint_tie

Topic: combinatorics   Node: aabcbade9128

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. IN-2536. Terminal quotients and pole means, experiments 70064, 79915, 79933 and 80108.

In the forest sample form, adjoining a common root over n vertices sends f to yf+(x−1)x^n. For the two forests of order 108 specified by the construction, their difference is (y−x) times the displayed quotient. Over the integers its first and last nonzero rows have x supports 96 through 103 and 98 through 101, both with mean 199/2. The third row has support 95 through 103 with mean 99.
-/

namespace BonsaiFlip
variable {R : Type} [CommRing R]

def cap (x y : R) (n : ℕ) (f : R) := y*f + (x-1)*x^n

lemma exchange (x y : R) (n : ℕ) (p r q s : R) :
    p * (r * cap x y n (q*s)) - q * (s * cap x y n (p*r)) =
      (x-1)*x^n*(p*r-q*s) := by
  unfold cap
  ring

lemma bridge (x y p r q s : R) :
    p * cap x y 45 (r * cap x y 23 (q*s)) -
    q * cap x y 44 (s * cap x y 23 (p*r)) =
    (x-1)*x^44*(x*p-q) + y*(x-1)*x^23*(p*r-q*s) := by
  unfold cap
  ring

lemma cross (x y a b c d : R) :
    cap x y 53 (c*a) * cap x y 53 (d*b) - cap x y 53 (c*b) * cap x y 53 (d*a) =
    y*(x-1)*x^53*(c-d)*(a-b) := by
  unfold cap
  ring

end BonsaiFlip

open BonsaiFlip in
set_option maxHeartbeats 2000000 in
theorem bonsai_terminal_endpoint_tie {R : Type} [CommRing R] (x y : R) :
    let l := y+x-1
    let p := cap x y 1 l
    let q := cap x y 2 p
    let r := cap x y 2 (l^2)
    let s := l^2
    let u := r * cap x y 5 (q*s)
    let w := s * cap x y 5 (p*r)
    let z := u * cap x y 11 (q*w)
    let t := w * cap x y 11 (p*u)
    let a := p * cap x y 45 (z * cap x y 23 (q*t))
    let b := q * cap x y 44 (t * cap x y 23 (p*z))
    let c := l * cap x y 3 q
    let d := cap x y 4 (p^2)
    cap x y 53 (c*a) * cap x y 53 (d*b) - cap x y 53 (c*b) * cap x y 53 (d*a) =
      (y-x)*x^95*(
        y^2*(-x+7*x^2-21*x^3+35*x^4-35*x^5+21*x^6-7*x^7+x^8) +
        y^3*(-1+9*x-35*x^2+77*x^3-106*x^4+94*x^5-52*x^6+16*x^7-2*x^8) +
        y^4*(2-15*x+49*x^2-92*x^3+110*x^4-86*x^5+42*x^6-11*x^7+x^8) +
        y^5*(-1+7*x-21*x^2+37*x^3-42*x^4+30*x^5-12*x^6+2*x^7) +
        y^6*(-x^3+3*x^4-3*x^5+x^6)) := by
  intro l p q r s u w z t a b c d
  have h : p*r - q*s = -x^2*(x-1)^2*(y-1) := by
    unfold r s q p l cap
    ring
  have e : x*p-q = -y^2*(y-1) := by
    unfold q p l cap
    ring
  have f : c-d = -x*(x-1)*(y-1)*(y-x)*(x+y) := by
    unfold c d q p l cap
    ring
  have g : p*z - q*t = -x^18*(x-1)^4*(y-1) := by
    unfold z t
    rw [exchange]
    unfold u w
    rw [exchange,h]
    ring
  have k : a-b = -x^41*(x-1)*y*(y-1)*((x-1)^4+x^3*y) := by
    unfold a b
    rw [bridge,e,g]
    ring
  rw [cross,f,k]
  ring
