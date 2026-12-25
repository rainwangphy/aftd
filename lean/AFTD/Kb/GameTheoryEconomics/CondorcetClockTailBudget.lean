import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoBox
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_tail_budget

Topic: social_choice   Node: 5994db486985

Provenance: helper lemma. OP-4157, IN-2737. See state/campaigns/condorcet_four_tools/clock_tail.md. Uniform clocks estimate from experiments 77886, 77887, 77890, 77891, 77902 and 77904.

From fast mass .24 up to .42, each binding retention branch admits a single constant multiplier and a corresponding positive coefficient of suffix credit. The coefficient is valid over the whole interval.
-/

namespace ClockTail
open ClockEcho
noncomputable section
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000

def gamma (b : Bool) : ℝ := if b then 9419938/10000000 else 8090272/10000000
def gain (b : Bool) : ℝ := if b then 13744629/10000000 else 12414962/10000000
def low : ℝ := 58/100
def eps : ℝ := 3/200000
def weight (s : Bool) : ℝ := if s then 1 else low
def mix (Y x y : ℝ) := ((1-Y)*x+(Y-low)*y)/(1-low)

def hom (b : Bool) (s w : ℝ) :=
  let U := (s-w/ClockQuad.H)*(999/1000*s-461/1000*w/ClockQuad.H)
  let x := (s-w)*s
  let y := x-U
  let k := x^2+2*x*y+3*y^2
  let j := 4*(x^2+x*y+y^2)-56/25*s^4
  k*U+j*s*(w*(1-gamma b)-gain b*((ClockQuad.β-cut b)*s-w))

lemma budget_piece (b : Bool) (x y : ℝ) (xl : 0 ≤ x) (yl : 0 ≤ y) :
    0 ≤ hom b (x+y) ((24*x+30*y)/100) ∧
    0 ≤ hom b (x+y) ((30*x+36*y)/100) ∧
    0 ≤ hom b (x+y) ((36*x+42*y)/100) := by
  cases b <;> simp only [hom,gamma,gain,cut,room,ClockQuad.β,ClockQuad.H,
    Bool.false_eq_true,if_true,if_false] <;> refine ⟨?_,?_,?_⟩ <;> ring_nf <;> positivity

lemma one_budget (b : Bool) (w : ℝ) (wl : 6/25 ≤ w) (wh : w ≤ 21/50) :
    0 ≤ hom b 1 w := by
  rcases le_total w (30/100) with m|m
  · have a := (budget_piece b ((30-100*w)/6) ((100*w-24)/6) (by linarith) (by linarith)).1
    convert a using 2 <;> ring
  rcases le_total w (36/100) with r|r
  · have a := (budget_piece b ((36-100*w)/6) ((100*w-30)/6) (by linarith) (by linarith)).2.1
    convert a using 2 <;> ring
  · have a := (budget_piece b ((42-100*w)/6) ((100*w-36)/6) (by linarith) (by linarith)).2.2
    convert a using 2 <;> ring

structure Mark where
  s : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def powers (t : ℝ) : Mark := ⟨1,t,t^2,t^3⟩
def succMass (a : Mark) := a.s - a.x
def sym (i j k : Mark → ℝ) (a b c : Mark) :=
  (i a*j b*k c + i a*k b*j c + j a*i b*k c + j a*k b*i c + k a*i b*j c + k a*j b*i c)/6

def list00 (h t : ℝ) (a b c : Mark) : ℝ :=
  ((13604)*h^4*sym Mark.s Mark.s Mark.s a b c +
   (-4705771)*h^3*t*sym Mark.s Mark.s Mark.s a b c +
   (9461964)*h^3*sym Mark.s Mark.s Mark.x a b c +
   (15205680)*h^2*t*sym Mark.s Mark.s Mark.x a b c +
   (2111054)*h^2*sym Mark.s Mark.s Mark.y a b c +
   (-12930732)*h^1*t*sym Mark.s Mark.s Mark.y a b c +
   (-1990331)*h^1*sym Mark.s Mark.s Mark.z a b c +
   (3880902)*t*sym Mark.s Mark.s Mark.z a b c +
   (-26262142)*h^2*sym Mark.s Mark.x Mark.x a b c +
   (-4690225)*h^1*t*sym Mark.s Mark.x Mark.x a b c +
   (10346520)*h^1*sym Mark.s Mark.x Mark.y a b c +
   (3842017)*t*sym Mark.s Mark.x Mark.y a b c +
   (857981)*sym Mark.s Mark.x Mark.z a b c +
   (-386510)*sym Mark.s Mark.y Mark.y a b c +
   (14383298)*h^1*sym Mark.x Mark.x Mark.x a b c +
   (-1044175)*t*sym Mark.x Mark.x Mark.x a b c +
   (-7816034)*sym Mark.x Mark.x Mark.y a b c)/10000000

def list01 (h t : ℝ) (a b c : Mark) : ℝ :=
  ((1666857)*h^4*sym Mark.s Mark.s Mark.s a b c +
   (-9756938)*h^3*t*sym Mark.s Mark.s Mark.s a b c +
   (2500000)*h^3*sym Mark.s Mark.s Mark.x a b c +
   (48464690)*h^2*t*sym Mark.s Mark.s Mark.x a b c +
   (-656128)*h^2*sym Mark.s Mark.s Mark.y a b c +
   (-26590998)*h^1*t*sym Mark.s Mark.s Mark.y a b c +
   (3550848)*h^1*sym Mark.s Mark.s Mark.z a b c +
   (79781)*t*sym Mark.s Mark.s Mark.z a b c +
   (-13024415)*h^2*sym Mark.s Mark.x Mark.x a b c +
   (-61216304)*h^1*t*sym Mark.s Mark.x Mark.x a b c +
   (4669757)*h^1*sym Mark.s Mark.x Mark.y a b c +
   (49104117)*t*sym Mark.s Mark.x Mark.y a b c +
   (-4653279)*sym Mark.s Mark.x Mark.z a b c +
   (83090)*sym Mark.s Mark.y Mark.y a b c +
   (27032282)*h^1*sym Mark.x Mark.x Mark.x a b c +
   (-84347)*t*sym Mark.x Mark.x Mark.x a b c +
   (-20532245)*sym Mark.x Mark.x Mark.y a b c)/10000000

def list10 (h t : ℝ) (a b c : Mark) : ℝ :=
  ((157)*h^5*sym Mark.s Mark.s Mark.s a b c +
   (-5289361)*h^4*t*sym Mark.s Mark.s Mark.s a b c +
   (8177390)*h^4*sym Mark.s Mark.s Mark.x a b c +
   (14344062)*h^3*t*sym Mark.s Mark.s Mark.x a b c +
   (-1736166)*h^3*sym Mark.s Mark.s Mark.y a b c +
   (-1408318)*h^2*t*sym Mark.s Mark.s Mark.y a b c +
   (868083)*h^2*sym Mark.s Mark.s Mark.z a b c +
   (-3582315)*h^1*t*sym Mark.s Mark.s Mark.z a b c +
   (-24768924)*h^3*sym Mark.s Mark.x Mark.x a b c +
   (-3581213)*h^2*t*sym Mark.s Mark.x Mark.x a b c +
   (16100619)*h^2*sym Mark.s Mark.x Mark.y a b c +
   (-9964585)*h^1*t*sym Mark.s Mark.x Mark.y a b c +
   (-280819)*h^1*sym Mark.s Mark.x Mark.z a b c +
   (7692847)*t*sym Mark.s Mark.x Mark.z a b c +
   (-3064836)*h^1*sym Mark.s Mark.y Mark.y a b c +
   (745957)*t*sym Mark.s Mark.y Mark.y a b c +
   (0)*sym Mark.s Mark.y Mark.z a b c +
   (18103679)*h^2*sym Mark.x Mark.x Mark.x a b c +
   (-1471458)*h^1*t*sym Mark.x Mark.x Mark.x a b c +
   (-16072138)*h^1*sym Mark.x Mark.x Mark.y a b c +
   (2136347)*t*sym Mark.x Mark.x Mark.y a b c +
   (-3416014)*sym Mark.x Mark.x Mark.z a b c +
   (6551272)*sym Mark.x Mark.y Mark.y a b c)/10000000

def list11 (h t : ℝ) (a b c : Mark) : ℝ :=
  ((406892)*h^5*sym Mark.s Mark.s Mark.s a b c +
   (-9826674)*h^4*t*sym Mark.s Mark.s Mark.s a b c +
   (10119178)*h^4*sym Mark.s Mark.s Mark.x a b c +
   (46243186)*h^3*t*sym Mark.s Mark.s Mark.x a b c +
   (-14672304)*h^3*sym Mark.s Mark.s Mark.y a b c +
   (-9496038)*h^2*t*sym Mark.s Mark.s Mark.y a b c +
   (5539475)*h^2*sym Mark.s Mark.s Mark.z a b c +
   (-8103590)*h^1*t*sym Mark.s Mark.s Mark.z a b c +
   (-28131577)*h^3*sym Mark.s Mark.x Mark.x a b c +
   (-80000000)*h^2*t*sym Mark.s Mark.x Mark.x a b c +
   (51708449)*h^2*sym Mark.s Mark.x Mark.y a b c +
   (45589804)*h^1*t*sym Mark.s Mark.x Mark.y a b c +
   (-13522962)*h^1*sym Mark.s Mark.x Mark.z a b c +
   (23022950)*t*sym Mark.s Mark.x Mark.z a b c +
   (-12111539)*h^1*sym Mark.s Mark.y Mark.y a b c +
   (-18781619)*t*sym Mark.s Mark.y Mark.y a b c +
   (6946709)*sym Mark.s Mark.y Mark.z a b c +
   (28736640)*h^2*sym Mark.x Mark.x Mark.x a b c +
   (45683589)*h^1*t*sym Mark.x Mark.x Mark.x a b c +
   (-59466607)*h^1*sym Mark.x Mark.x Mark.y a b c +
   (-37793027)*t*sym Mark.x Mark.x Mark.y a b c +
   (-20310337)*sym Mark.x Mark.x Mark.z a b c +
   (48364573)*sym Mark.x Mark.y Mark.y a b c)/10000000

def offer (B s : Bool) (h t : ℝ) (a b c : Mark) :=
  if B then (if s then list11 h t a b c else list10 h t a b c)
  else (if s then list01 h t a b c else list00 h t a b c)
def price (B : Bool) (Y t : ℝ) (a b c : Mark) :=
  mix Y (offer B false 1 t a b c) (offer B true 1 t a b c)

end
end ClockTail

open ClockTail ClockEcho
set_option maxHeartbeats 5000000

theorem condorcet_clock_tail_budget
    (b : Bool) (w : ℝ) (wl : 6/25 ≤ w) (wh : w ≤ 21/50) :
    J w*gain b*(ClockQuad.β-cut b-w) ≤ K w*cap w+J w*w*(1-gamma b) := by
  have p := one_budget b w wl wh
  unfold hom at p
  dsimp only at p
  unfold J K cap
  dsimp only
  linarith only [p]
