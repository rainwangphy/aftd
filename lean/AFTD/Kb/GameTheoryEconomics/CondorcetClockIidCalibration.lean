import AFTD.Prelude

/-!
# condorcet_clock_iid_calibration

Topic: social_choice   Node: 7d808c74169d

Provenance: helper lemma. OP-4157, IN-2704. Independent time comparison for the competing-clock construction. See state/campaigns/condorcet_four_tools/clock_band.md. Experiments 77045 to 77047. This is a bivariate polynomial inequality on the unit square.

For x and v in the unit interval let a=1−.42x and b=a−(1−v)(1−x)(.999−.461x). Let P be (1−a^4)/4 + b(1−a^3)/3 + b²(1−a²)/2 + b³(1−a), S the sum of P and the specified degree-seven polynomial tail at (x,1), and β=.50015. Then βP≤.42S and β(a^4−b^4)S≤(S−βP/.42)(.999S−.461βP/.42). These are algebraic tests for preserving the readiness curve for four identical independent histories.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

noncomputable section
namespace ClockQuad
set_option maxHeartbeats 20000000
set_option maxRecDepth 12000

def β : ℝ := 10003/20000
def H : ℝ := 21/50

def tail (x t : ℝ) : ℝ :=
  293916543*x^7/50000000000 - 40166469*x^6*t/1000000000 +
    20186985777*x^5*t^2/250000000000 - 21612213*x^4*t^3/1000000000 -
    1944769519*x^3*t^4/50000000000 + 45939033*x^2*t^5/1000000000 -
    21021021021*x*t^6/50000000000 + 62711768229*t^7/125000000000

def before (a b t v : ℝ) : ℝ :=
  (t^4-a^4)*t^3*v^3/4 + b*(t^3-a^3)*t^2*v^2/3 +
    b^2*(t^2-a^2)*t*v/2 + b^3*(t-a)

def shape (x t : ℝ) : ℝ := (t-x)*(999*t-461*x)/1000

def slack (a b t v P S : ℝ) : ℝ :=
  shape (β*P/H) S*t*v - β*(a^4*t^4*v^4-b^4)*S

def charge (x y z w : ℝ) : ℝ :=
  let t := x+y
  let v := z+w
  let a := t-H*x
  let b := a*t*v - w*shape x t
  let P := before a b t v
  slack a b t v P (P + tail x t*v^3)

lemma budget (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    let t := x+y
    let v := z+w
    let a := t-H*x
    let b := a*t*v - w*shape x t
    let P := before a b t v
    β*P ≤ H*(P + tail x t*v^3) := by
  dsimp only [H,β,before,shape,tail]
  apply sub_nonneg.mp
  ring_nf
  positivity

lemma weighted (x y z w : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) :
    0 ≤ (x+y)^5 * charge x y z w := by
  unfold charge
  dsimp only [slack,before,tail,β,H,shape]
  ring_nf
  positivity

end ClockQuad
open ClockQuad

theorem condorcet_clock_iid_calibration (x v : ℝ) (hx : 0 ≤ x) (ex : x ≤ 1)
    (hv : 0 ≤ v) (ev : v ≤ 1) :
    let a := 1 - ClockQuad.H*x
    let b := a-(1-v)*ClockQuad.shape x 1
    let P := ClockQuad.before a b 1 1
    let S := P + ClockQuad.tail x 1
    ClockQuad.β*P ≤ ClockQuad.H*S ∧
      ClockQuad.β*(a^4-b^4)*S ≤ ClockQuad.shape (ClockQuad.β*P/ClockQuad.H) S := by
  have a := ClockQuad.budget x (1-x) v (1-v) hx (sub_nonneg.mpr ex) hv (sub_nonneg.mpr ev)
  have b := ClockQuad.weighted x (1-x) v (1-v) hx (sub_nonneg.mpr ex) hv (sub_nonneg.mpr ev)
  unfold ClockQuad.charge ClockQuad.slack at b
  simp only [show x+(1-x)=1 by ring,show v+(1-v)=1 by ring,one_pow,one_mul,mul_one,
    sub_nonneg] at a b
  exact ⟨a,b⟩
