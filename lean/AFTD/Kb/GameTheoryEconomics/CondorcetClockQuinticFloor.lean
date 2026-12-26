import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_quintic_floor

Topic: social_choice   Node: e6026a7cd513

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

At any observation with time parameter q in [1/5,1], the survival of a clock started at one and obeying the quadratic speed cap is at least .58+.42 times the quintic lift of q. The step is positive and at most 10⁻¹².
-/

namespace ClockGuard
open ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

def g (q : ℝ) := (7091762-7368560*q-1332839*q^2+1609668*q^3)/10000000
def lift (q : ℝ) := q*(1-(1-q)*g q)
def bound (q : ℝ) := 29/50+21/50*lift q
def jitter : ℝ := 999999999/1000000000
def slope (q : ℝ) :=
  (2908238+14460322*(1+jitter)*q-6035721*3*q^2-2942507*4*q^3+
    1609668*5*jitter^4*q^4)/10000000

lemma zone {q : ℝ} (l : 0 ≤ q) (u : q ≤ 1) : 0 < g q ∧ g q ≤ 3/4 ∧
    0 ≤ lift q ∧ lift q ≤ q := by
  have g0 : 0 < g q := by
    have eq : g q = (31 + 5205234*(1-q)+3496165*(1-q)^2+1609668*q*(1-q)^2 -
      1609668*(1-q)^2)/10000000 := by unfold g; ring
    have := sub_nonneg.mpr u
    rw [eq]
    linarith only [this, sq_nonneg (1-q),mul_nonneg l (sq_nonneg (1-q))]
  have g1 : g q ≤ 3/4 := by
    unfold g
    linarith only [l, sq_nonneg q, mul_nonneg l (sub_nonneg.mpr u),
      mul_nonneg (sq_nonneg q) (sub_nonneg.mpr u)]
  unfold lift
  exact ⟨g0,g1,mul_nonneg l (by nlinarith),mul_le_of_le_one_right l
    (sub_le_self _ (mul_nonneg (sub_nonneg.mpr u) g0.le))⟩

lemma ratio {q : ℝ} (ql : 1/5 ≤ q) (qh : q ≤ 1) :
    0 ≤ slope q ∧ ClockEcho.dist q q * bar (lift q) ≤ dg (jitter*q) * bar q * slope q := by
  have a (y z : ℝ) (yl : 0 ≤ y) (zl : 0 ≤ z) :
      let t := y+z
      let x := y+z/5
      let J := jitter*x
      let D := 21/50*t^2+59/500*J*t+461/1000*J^2
      let b := 269/500*t+461/1000*x
      let f := t^4-(t-x)*(7091762*t^3-7368560*x*t^2-1332839*x^2*t+1609668*x^3)/10000000
      let s := (2908238*t^4+14460322*(1+jitter)*x*t^3-6035721*3*x^2*t^2-2942507*4*x^3*t+
        1609668*5*jitter^4*x^4)/10000000
      0 ≤ s ∧ (269/500*t^2+461/1000*(2*x*t-x^2))*f*(269/500*t^5+461/1000*x*f)
        ≤ D*b*s*t^4 := by
    dsimp only [jitter]
    constructor
    · ring_nf; positivity
    · apply sub_nonneg.mp; ring_nf; positivity
  have h := a ((5*q-1)/4) (5*(1-q)/4) (by linarith) (by linarith)
  dsimp only at h
  rw [show (5*q-1)/4+5*(1-q)/4=1 by ring, show (5*q-1)/4+5*(1-q)/4/5=q by ring] at h
  unfold slope ClockEcho.dist bar lift g dg
  exact ⟨by linarith only [h.1],by linarith only [mul_le_mul_of_nonneg_left h.2 (show 0 ≤ q by linarith)]⟩

lemma move {q v : ℝ} (vl : 0 ≤ v) (vq : v ≤ q) (h : jitter*q ≤ v) :
    (q-v)*slope q ≤ lift q-lift v := by
  have ql := vl.trans vq
  have low : 0 ≤ jitter*q := by unfold jitter; positivity
  have j : jitter*q ≤ q := h.trans vq
  have t : 5*(jitter*q)^4 ≤ q^4+q^3*v+q^2*v^2+q*v^3+v^4 := by
    have eq : 5*(jitter*q)^4 = (jitter*q)^4+(jitter*q)^3*(jitter*q)+
        (jitter*q)^2*(jitter*q)^2+(jitter*q)*(jitter*q)^3+(jitter*q)^4 := by ring
    rw [eq]
    gcongr
  have e : q^2+q*v+v^2 ≤ 3*q^2 := by
    rw [show 3*q^2=q^2+q*q+q^2 by ring]; gcongr
  have f : q^3+q^2*v+q*v^2+v^3 ≤ 4*q^3 := by
    rw [show 4*q^3=q^3+q^2*q+q*q^2+q^3 by ring]; gcongr
  have k := sub_nonneg.mpr vq
  unfold slope lift g
  linarith only [mul_le_mul_of_nonneg_left t k,mul_le_mul_of_nonneg_left e k,
    mul_le_mul_of_nonneg_left f k,mul_le_mul_of_nonneg_left h k]

lemma jump (q v h : ℝ) (l : 1/5 ≤ q) (qh : q ≤ 1) (vl : 0 ≤ v) (vh : v ≤ 1)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (eq : 21/50*(q-v)*ClockEcho.dist q v = h*dg v*bar q) :
    bound v ≤ bound q - h*cap (1-bound q) := by
  have ql : 0 ≤ q := by linarith
  have bp : 0 ≤ bar q := by unfold bar; positivity
  have bu : bar q ≤ q := by unfold bar; nlinarith
  obtain ⟨al,ah⟩ := dg_bound vl vh
  have ap : 0 ≤ dg v := by linarith
  have dl : 1/2 ≤ ClockEcho.dist q v := by unfold ClockEcho.dist; nlinarith
  have dp : 0 < ClockEcho.dist q v := by linarith
  have dq : ClockEcho.dist q v ≤ ClockEcho.dist q q := by
    have s := mul_nonneg (mul_nonneg hp.le ap) bp
    have g : v ≤ q := by
      by_contra! lt
      have neg := mul_neg_of_neg_of_pos (show 21/50*(q-v) < 0 by linarith) dp
      linarith only [eq,neg,s]
    unfold ClockEcho.dist
    nlinarith
  have vq : v ≤ q := by
    by_contra! lt
    have neg := mul_neg_of_neg_of_pos (show 21/50*(q-v) < 0 by linarith) dp
    linarith only [eq,neg,mul_nonneg (mul_nonneg hp.le ap) bp]
  have vlq : jitter*q ≤ v := by
    have z := mul_le_mul ah bu bp (by norm_num : (0:ℝ) ≤ 1)
    have b := mul_le_mul_of_nonneg_left z hp.le
    have c := mul_le_mul_of_nonneg_right dl (sub_nonneg.mpr vq)
    unfold jitter
    linarith only [eq,b,c,ql,mul_le_mul_of_nonneg_right hs ql]
  obtain ⟨gl,ratio⟩ := ratio l qh
  have sub : dg (jitter*q) ≤ dg v := by
    have y : 0 ≤ jitter*q := by unfold jitter; positivity
    unfold dg
    gcongr
  have lu := move vl vq vlq
  have bs : 0 ≤ bar (lift q) := by
    have z := (zone ql qh).2.2.1
    unfold bar
    positivity
  have s1 : ClockEcho.dist q v*bar (lift q) ≤ dg v*bar q*slope q :=
    (mul_le_mul_of_nonneg_right dq bs).trans (ratio.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right sub bp) gl))
  rw [show cap (1-bound q) = bar (lift q) by unfold cap bound ClockQuad.H bar; ring]
  unfold bound
  apply le_of_mul_le_mul_left _ dp
  linarith only [mul_le_mul_of_nonneg_left s1 hp.le,mul_le_mul_of_nonneg_left lu dp.le,
    congrArg (· * slope q) eq]
end
end ClockGuard

open ClockEcho ClockGuard
set_option maxHeartbeats 8000000

theorem condorcet_clock_quintic_floor (h : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (init : x 0 = 1)
    (up : ∀ j ≤ n, x j ≤ 1)
    (step : ∀ j < n, x j - h*ClockEcho.cap (1-x j) ≤ x (j+1)) (q : ℝ)
    (ql : 1/5 ≤ q) (qh : q ≤ 1)
    (time : (1-(1-h)^n)*ClockEcho.dg q = 21/50*(1-q)) :
    ClockGuard.bound q ≤ x n := by
  induction n generalizing q with
  | zero =>
    simp only [pow_zero,sub_self,zero_mul] at time
    have e : q = 1 := by linarith
    rw [e,init]
    norm_num [ClockGuard.bound,ClockGuard.lift,ClockGuard.g]
  | succ n ih =>
    have a : 0 ≤ 1-h := by linarith
    have b : 1-h ≤ 1 := by linarith
    obtain ⟨r,rl,rh,rt⟩ := ClockEcho.present (1-(1-h)^n)
      (sub_nonneg.mpr (pow_le_one₀ a b)) (sub_le_self _ (pow_nonneg a n))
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
    have qr : q ≤ r := by
      have p : 0 ≤ ClockEcho.dg q := (by norm_num : (0:ℝ) ≤ 21/50).trans
        (ClockEcho.dg_bound (by linarith) qh).1
      have b : 0 ≤ ClockEcho.bar r := by unfold ClockEcho.bar; positivity
      have d : 0 < ClockEcho.dist r q := by
        unfold ClockEcho.dist
        nlinarith [mul_nonneg rl (sub_nonneg.mpr qh)]
      by_contra! bad
      have t := mul_neg_of_neg_of_pos (show 21/50*(r-q) < 0 by linarith) d
      exact (not_lt.mpr (mul_nonneg (mul_nonneg hp.le p) b)) (eq ▸ t)
    have pre := ih (fun j hj => up j (by omega)) (fun j hj => step j (by omega)) r (ql.trans qr) rh rt
    have lo : 58/100 ≤ ClockGuard.bound r := by
      unfold ClockGuard.bound
      linarith [(ClockGuard.zone rl rh).2.2.1]
    exact (ClockGuard.jump r q h (ql.trans qr) rh (by linarith) qh hp hs eq).trans
      ((ClockEcho.update _ _ h lo pre (up n (by omega)) hp hs).trans (step n (by omega)))
