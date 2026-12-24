import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockEndpointPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_elapsed_floor

Topic: social_choice   Node: c02a0584ffc1

Provenance: helper lemma. OP-4157, IN-2719. Experiment 77354, state/campaigns/condorcet_four_tools/clock_echo_box.md.

Starting at one, a survival sequence bounded above by one and dropping by at most a tick times the quadratic ceiling stays above .58+.42q²(1.999−.999q). Here q is determined by the cumulative exponential time at that tick and ticks have size at most 10^(-12).
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open ClockQuad
namespace ClockEcho
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 30000

def bar (q : ℝ) := q*(269/500+461/1000*q)
def dist (q v : ℝ) := 269/500+461/1000*(q+v-q*v)
def rho : ℝ := 999999/1000000
def gain (q : ℝ) := (1999/1000)*(1+rho) - 2997/1000*q

lemma dg_bound {q : ℝ} (ql : 0 ≤ q) (qh : q ≤ 1) :
    21/50 ≤ dg q ∧ dg q ≤ 1 := by
  unfold dg
  constructor <;> nlinarith
lemma phi_range {q : ℝ} (ql : 0 ≤ q) (qh : q ≤ 1) :
    0 ≤ phi q ∧ phi q ≤ q := by
  unfold phi
  have l : 0 ≤ 1999/1000-999/1000*q := by linarith
  constructor
  · positivity
  · linarith only [mul_nonneg (mul_nonneg ql (sub_nonneg.mpr qh))
      (show 0 ≤ 1-999/1000*q by linarith)]
lemma bar_cap (q : ℝ) : cap (1-slow q) = bar (phi q) := by
  unfold cap slow ClockQuad.H bar
  ring

lemma ratio (q : ℝ) (ql : 0 ≤ q) (qh : q ≤ 1) :
    dist q q*bar (phi q) ≤ dg (rho*q)*bar q*(q*gain q) := by
  have aux (y z : ℝ) (yl : 0 ≤ y) (zl : 0 ≤ z) :
      let t := y+z
      let l := 1999/1000*t-999/1000*y
      let m := 269/500*t^2+461/1000*(2*y*t-y^2)
      let a := 21/50*t^2+59/500*t*(rho*y)+461/1000*(rho*y)^2
      m*l*(269/500*t^3+461/1000*y^2*l) ≤
        a*(269/500*t+461/1000*y)*(1999/1000*(1+rho)*t-2997/1000*y)*t^2 := by
    dsimp only [rho]
    apply sub_nonneg.mp
    ring_nf
    positivity
  have v := aux q (1-q) ql (sub_nonneg.mpr qh)
  simp only [show q+(1-q)=1 by ring] at v
  unfold dist bar dg gain phi
  linarith only [mul_le_mul_of_nonneg_left v (sq_nonneg q)]

lemma jump (q v h : ℝ) (ql : 0 ≤ q) (qh : q ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (eq : 21/50*(q-v)*dist q v = h*dg v*bar q) :
    slow v ≤ slow q - h*cap (1-slow q) := by
  have bp : 0 ≤ bar q := by unfold bar; positivity
  have bu : bar q ≤ q := by unfold bar; nlinarith
  obtain ⟨al,ah⟩ := dg_bound vl vh
  have ap : 0 ≤ dg v := by linarith
  have dl : 1/2 ≤ dist q v := by unfold dist; nlinarith
  have dp : 0 < dist q v := by linarith
  have dq : dist q v ≤ dist q q := by
    have s := mul_nonneg (mul_nonneg hp.le ap) bp
    have g : v ≤ q := by
      by_contra! lt
      have neg := mul_neg_of_neg_of_pos (show 21/50*(q-v) < 0 by linarith) dp
      linarith only [eq,neg,s]
    unfold dist
    nlinarith
  have vq : v ≤ q := by
    by_contra! lt
    have neg := mul_neg_of_neg_of_pos (show 21/50*(q-v) < 0 by linarith) dp
    linarith only [eq,neg,mul_nonneg (mul_nonneg hp.le ap) bp]
  have vlq : rho*q ≤ v := by
    have z := mul_le_mul ah bu bp (by norm_num : (0:ℝ) ≤ 1)
    have b := mul_le_mul_of_nonneg_left z hp.le
    have c := mul_le_mul_of_nonneg_right dl (sub_nonneg.mpr vq)
    unfold rho
    linarith only [eq,b,c,ql,mul_le_mul_of_nonneg_right hs ql]
  have gl : 0 ≤ gain q := by unfold gain rho; linarith
  have s : dg (rho*q) ≤ dg v := by
    have y : 0 ≤ rho*q := by unfold rho; positivity
    unfold dg
    gcongr
  have lu : (q-v)*(q*gain q) ≤ phi q - phi v := by
    have c : q*gain q ≤ 1999/1000*(q+v)-999/1000*(q^2+q*v+v^2) := by
      unfold gain
      nlinarith [mul_le_mul_of_nonneg_left vq ql]
    unfold phi
    linarith only [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr vq)]
  have bs : 0 ≤ bar (phi q) := by
    have z := (phi_range ql qh).1
    unfold bar
    positivity
  have s1 : dist q v*bar (phi q) ≤ dg v*bar q*(q*gain q) :=
    (mul_le_mul_of_nonneg_right dq bs).trans ((ratio q ql qh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s bp) (mul_nonneg ql gl)))
  rw [bar_cap]
  unfold slow
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_le_mul_of_nonneg_left s1 hp.le,mul_le_mul_of_nonneg_left lu dp.le,
    congrArg (· * (q*gain q)) eq]

lemma present (z : ℝ) (l : 0 ≤ z) (u : z ≤ 1) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ z*dg q = (21/50)*(1-q) := by
  rcases l.eq_or_lt with e|p
  · exact ⟨1,zero_le_one,le_rfl,by rw [← e]; ring⟩
  obtain ⟨r,_,t⟩ := ClockMean.param p u
  refine ⟨1-r,sub_nonneg.mpr t.ru,by linarith [t.rp],?_⟩
  have eq := t.eq
  unfold ClockMean.den ClockQuad.H ClockQuad.shape at eq
  unfold dg
  linarith only [eq]

lemma update (a x h : ℝ) (al : 58/100 ≤ a) (ax : a ≤ x) (xu : x ≤ 1)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1) :
    a-h*cap (1-a) ≤ x-h*cap (1-x) := by
  have z : (1-x)+(1-a) ≥ 0 := by linarith
  have v : 0 ≤ 1-h*((1460/1000)/ClockQuad.H-(461/1000)/ClockQuad.H^2*((1-x)+(1-a))) := by
    unfold ClockQuad.H
    linarith only [mul_nonneg hp.le z,hs]
  unfold cap ClockQuad.H
  unfold ClockQuad.H at v
  linarith only [mul_nonneg (sub_nonneg.mpr ax) v]
end
end ClockEcho

theorem condorcet_clock_elapsed_floor (h : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (init : x 0 = 1)
    (up : ∀ j ≤ n, x j ≤ 1)
    (step : ∀ j < n, x j - h*ClockEcho.cap (1-x j) ≤ x (j+1)) (q : ℝ)
    (ql : 0 ≤ q) (qh : q ≤ 1)
    (time : (1-(1-h)^n)*ClockEcho.dg q = 21/50*(1-q)) :
    ClockEcho.slow q ≤ x n := by
  induction n generalizing q with
  | zero =>
    simp only [pow_zero,sub_self,zero_mul] at time
    have e : q = 1 := by linarith
    rw [e,init]
    norm_num [ClockEcho.slow,ClockEcho.phi]
  | succ n ih =>
    have a : 0 ≤ 1-h := by linarith
    have b : 1-h ≤ 1 := by linarith
    obtain ⟨r,rl,rh,rt⟩ := ClockEcho.present (1-(1-h)^n)
      (sub_nonneg.mpr (pow_le_one₀ a b)) (sub_le_self _ (pow_nonneg a n))
    have pre := ih (fun j hj => up j (by omega)) (fun j hj => step j (by omega)) r rl rh rt
    have eq : 21/50*(r-q)*ClockEcho.dist r q = h*ClockEcho.dg q*ClockEcho.bar r := by
      rw [pow_succ] at time
      have c : (1-h)^n * ClockEcho.dg r = ClockEcho.bar r := by
        unfold ClockEcho.dg at rt ⊢
        unfold ClockEcho.bar
        linarith only [rt]
      unfold ClockEcho.bar ClockEcho.dg at c
      unfold ClockEcho.dg at time
      unfold ClockEcho.dist ClockEcho.dg ClockEcho.bar
      linear_combination -(21/50+59/500*r+461/1000*r^2)*time -
        ((1-h)*(21/50+59/500*q+461/1000*q^2))*c
    have lo : 58/100 ≤ ClockEcho.slow r := by
      unfold ClockEcho.slow
      linarith [(ClockEcho.phi_range rl rh).1]
    exact (ClockEcho.jump r q h rl rh ql qh hp hs eq).trans
      ((ClockEcho.update _ _ h lo pre (up n (by omega)) hp hs).trans (step n (by omega)))
