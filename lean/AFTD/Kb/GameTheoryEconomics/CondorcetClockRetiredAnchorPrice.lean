import AFTD.Prelude

/-!
# condorcet_clock_retired_anchor_price

Topic: social_choice   Node: 7d287f59999a

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77245, 77251, 77256, 77259 and 77261. See state/campaigns/condorcet_four_tools/clock_after.md. A price calculation for shared clocks only.

Take the mixture of four binomial rows with zero to three private .42 seeds, and a shared past f between zero and .42. If W equals past L plus the remaining price and is positive and at most the initial amount, and a retention p in (0,1] obeys one of the two budget inequalities with pL in [0,.42], then the stated readiness-weighted tangent with variance weight 1.3 is nonnegative. This is the drift test after a common input has stopped.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000

def H : ℝ := 21/50
def target : ℝ := 10003/20000
def room : ℝ := (1-target)^4
def U (w : ℝ) := (1-w/H)*(999/1000-461/1000*w/H)
def J (w : ℝ) :=
  let a := 1-w
  let b := a-U w
  4*(a^2+a*b+b^2)-13/5
def K (w : ℝ) :=
  let a := 1-w
  let b := a-U w
  a^2+2*a*b+3*b^2

-- Inactive mass, raw echo at a common trigger, private early mass,
-- remaining early mass, and instantaneous readiness.
structure Row where
  q : ℝ
  v : ℝ
  y : ℝ
  r : ℝ
  e : ℝ

def row (z q i j k : ℝ) : Row :=
  ⟨q, q+i/2+j/3+k/4, i+j/2+k/3, i*z+j*z^2/2+k*z^3/3, i*z+j*z^2+k*z^3⟩
def mix (a b c d : ℝ) (u v w t : Row) : Row :=
  ⟨a*u.q+b*v.q+c*w.q+d*t.q, a*u.v+b*v.v+c*w.v+d*t.v,
   a*u.y+b*v.y+c*w.y+d*t.y, a*u.r+b*v.r+c*w.r+d*t.r, a*u.e+b*v.e+c*w.e+d*t.e⟩
def zero (z : ℝ) := row z 1 0 0 0
def one (z : ℝ) := row z (1-H) H 0 0
def two (z : ℝ) := row z ((1-H)^2) (2*H*(1-H)) (H^2) 0
def three (z : ℝ) := row z ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3)

def amount (f : ℝ) (u : Row) := (1-f)*(u.q+u.y) + f*u.v
def remaining (f : ℝ) (u : Row) := (1-f)*(u.q+u.r)
def tau (z : ℝ) := 96/100 - 6/10*z
def slope (z : ℝ) := (1460/1000-922/1000*tau z)/H
def intercept (z : ℝ) := 999/1000-461/1000*tau z^2

def charge (z w f : ℝ) (u : Row) :=
  K w * ((intercept z/(485/1000)-slope z)*amount f u +
    slope z * remaining f u - u.e + (13/5)*(w-H*tau z)^2) +
    J w * f * (u.v-u.y+u.r)

-- Homogeneous coordinates for the two independent bounded variables.
def hom (z t w s f q i j k : ℝ) :=
  let u := row 1 q i j k
  let r := 96/100*t-6/10*z
  let h := (1460/1000*t-922/1000*r)/H
  let l := 999/1000*t^2-461/1000*r^2
  let x := (s-w)*s
  let y := x-(s-w/H)*(999/1000*s-461/1000*w/H)
  let rem := i*z*t^2+j*z^2*t/2+k*z^3/3
  let cur := i*z*t^2+j*z^2*t+k*z^3
  (x^2+2*x*y+3*y^2) *
    (((l/(485/1000)-h*t)*t^2*amount f u +
        h*(1-f)*(q*t^3+rem)-cur*t)*s^2 + (13/5)*(w*t-s*H*r)^2*t^2) +
    (4*(x^2+x*y+y^2)-13/5*s^4)*s^2*f*t*((u.v-u.y)*t^3+rem)

lemma hom_one (z w f q i j k : ℝ) :
    hom z 1 w 1 f q i j k = charge z w f (row z q i j k) := by
  unfold hom charge K J U slope intercept tau amount remaining row
  dsimp only
  ring

lemma signs (w : ℝ) (lo : 0 ≤ w) (hi : w ≤ H) : 0 ≤ J w ∧ 0 < K w := by
  have a : 0 < 1-w := by unfold H at hi; linarith
  have jbound (b c : ℝ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      let s := b+c
      let x := (s-H*b)*s
      let y := x-c*(999/1000*s-461/1000*b)
      0 ≤ (4*(x^2+x*y+y^2)-13/5*s^4)*s^2 := by
    dsimp only [H]
    ring_nf
    positivity
  constructor
  · have e := jbound (w/H) (1-w/H) (by unfold H; positivity)
      (by unfold H at *; linarith)
    dsimp only at e
    unfold J U H
    unfold H at e
    dsimp only
    linarith only [e]
  · unfold K
    dsimp only
    nlinarith [sq_nonneg ((1-w)+(1-w-U w)),sq_nonneg (1-w-U w),
      sq_pos_of_pos a,sq_nonneg ((1-w)+2*(1-w-U w))]

end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 24000000
set_option maxRecDepth 24000

lemma c_zero_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w 0 (zero z) := by
  unfold zero
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) 0 1 0 0 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_zero_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w H (zero z) := by
  unfold zero
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) H 1 0 0 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_one_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w 0 (one z) := by
  unfold one
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) 0 (1-H) H 0 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_one_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w H (one z) := by
  unfold one
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) H (1-H) H 0 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_two_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w 0 (two z) := by
  unfold two
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) 0 ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_two_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w H (two z) := by
  unfold two
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) H ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_three_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w 0 (three z) := by
  unfold three
  rw [← hom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ hom a (a+b) (H*u) (u+v) 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
    dsimp only [hom, row, amount, H]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma c_three_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ charge z w H (three z) := by
  unfold three
  rw [← hom_one]
  rcases le_total w (H/2) with lo|hi
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ hom a (a+b) (H*u/2) (u+v) H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      dsimp only [hom, row, amount, H]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H) (1-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ hom a (a+b) (H*(u+v/2)) (u+v) H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      dsimp only [hom, row, amount, H]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H-1) (2-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring
end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 5000000

lemma interpolate (z w f : ℝ) (fl : 0 ≤ f) (fh : f ≤ H) (u : Row)
    (l : 0 ≤ charge z w 0 u) (r : 0 ≤ charge z w H u) : 0 ≤ charge z w f u := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr fh) l) (mul_nonneg fl r)
  have e : (H-f)*charge z w 0 u + f*charge z w H u = H*charge z w f u := by
    unfold charge amount remaining
    ring
  exact nonneg_of_mul_nonneg_right (e ▸ h) (by norm_num [H] : 0 < H)

lemma mixed {z w f a b c d : ℝ} (zl : 0 ≤ z) (zh : z ≤ 1)
    (wl : 0 ≤ w) (wh : w ≤ H) (fl : 0 ≤ f) (fh : f ≤ H)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c) (dl : 0 ≤ d) (tot : a+b+c+d=1) :
    0 ≤ charge z w f (mix a b c d (zero z) (one z) (two z) (three z)) := by
  have atRow (u v x t : Row) :
      charge z w f (mix a b c d u v x t) = a*charge z w f u+b*charge z w f v+
        c*charge z w f x+d*charge z w f t := by
    have m := congrArg (fun r => r*(K w*((13/5)*(w-H*tau z)^2))) tot
    unfold charge amount remaining mix
    dsimp only at *
    linarith only [m]
  rw [atRow]
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg al ?_) (mul_nonneg bl ?_))
    (mul_nonneg cl ?_)) (mul_nonneg dl ?_)
  · exact interpolate z w f fl fh _ (c_zero_0 z w zl zh wl wh) (c_zero_H z w zl zh wl wh)
  · exact interpolate z w f fl fh _ (c_one_0 z w zl zh wl wh) (c_one_H z w zl zh wl wh)
  · exact interpolate z w f fl fh _ (c_two_0 z w zl zh wl wh) (c_two_H z w zl zh wl wh)
  · exact interpolate z w f fl fh _ (c_three_0 z w zl zh wl wh) (c_three_H z w zl zh wl wh)

lemma amount_low (z f : ℝ) (fl : 0 ≤ f) (fh : f ≤ H) (a b c d : ℝ)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c) (dl : 0 ≤ d) (tot : a+b+c+d=1) :
    68/100 ≤ amount f (mix a b c d (zero z) (one z) (two z) (three z)) := by
  have u := sub_nonneg.mpr fh
  unfold amount mix zero one two three row H
  dsimp only
  unfold H at u
  linarith only [tot,al,bl,cl,dl,mul_nonneg al u,mul_nonneg bl u,mul_nonneg cl u,mul_nonneg dl u]

lemma affine (z : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) :
    0 ≤ intercept z ∧ intercept z ≤ slope z*(target-room) ∧ 0 ≤ slope z := by
  unfold intercept slope tau H room target
  constructor
  · nlinarith
  constructor
  · nlinarith [sq_nonneg z]
  · linarith

lemma admin (W T p : ℝ) (wp : 0 < W) (minw : 68/100 ≤ T) (le : W ≤ T)
    (pp : 0 < p)
    (budget : p*W ≤ target - (249/1000)*room ∨ p*(W-room) ≤ target-room) :
    T/(485/1000) - (T-W)/(target-room) ≤ 1/p := by
  have room0 : 0 < target-room := by norm_num [room,target]
  rw [le_div_iff₀ pp]
  have near : T/(485/1000) ≤ (T-room)/(target-room) := by
    norm_num [room,target] at *
    linarith
  rcases budget with hb|hb
  · have z : p*W ≤ 485/1000 := by
      unfold room target at hb
      linarith
    have r : T/(485/1000)-(T-W)/(target-room) ≤ W/(485/1000) := by
      norm_num [room,target]
      linarith
    apply le_trans (mul_le_mul_of_nonneg_right r pp.le)
    linarith only [z]
  · apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub near (le_refl ((T-W)/(target-room)))) pp.le)
    norm_num [room,target] at *
    linarith only [hb]
end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 6000000

lemma lower_tangent (z L p T W : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1)
    (pp : 0 < p) (pu : p ≤ 1) (wp : 0 < W) (low : 68/100 ≤ T) (le : W ≤ T)
    (budget : p*W ≤ target - (249/1000)*room ∨ p*(W-room) ≤ target-room) :
    p*((intercept z/(485/1000)-slope z)*T + slope z*(W-L) +
      (13/5)*(p*L-H*tau z)^2) ≤ U (p*L) := by
  have rp : 0 < target-room := by norm_num [room,target]
  obtain ⟨ip,ig,_⟩ := affine z zl zh
  have lo := admin W T p wp low le pp budget
  have q : intercept z/(target-room) ≤ slope z := (div_le_iff₀ rp).mpr ig
  have a : intercept z/(485/1000)*T - slope z*(T-W) ≤ intercept z*(1/p) := by
    have m := mul_le_mul_of_nonneg_left lo ip
    have n := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr le)
    rw [div_mul_eq_mul_div] at n
    rw [mul_sub,mul_div_assoc',mul_div_assoc'] at m
    rw [div_mul_eq_mul_div]
    linarith only [m,n]
  have c := mul_le_mul_of_nonneg_left a pp.le
  rw [show p*(intercept z*(1/p))=intercept z by field_simp] at c
  have e : U (p*L) = intercept z - slope z*(p*L) +
      (461/1000)/H^2 * (p*L-H*tau z)^2 := by
    unfold U slope intercept H
    ring
  rw [e]
  have s : p*(13/5) ≤ (461/1000)/H^2 := by unfold H; linarith
  linarith only [c,mul_le_mul_of_nonneg_right s (sq_nonneg (p*L-H*tau z))]

lemma close (z f L p : ℝ) (u : Row) (zl : 0 ≤ z) (zh : z ≤ 1)
    (fl : 0 ≤ f) (fh : f ≤ H) (pp : 0 < p) (pu : p ≤ 1)
    (wl : 0 ≤ p*L) (wh : p*L ≤ H)
    (wp : 0 < L + remaining f u)
    (low : 68/100 ≤ amount f u)
    (le : L + remaining f u ≤ amount f u)
    (budget : p*(L + remaining f u) ≤ target - (249/1000)*room ∨
      p*(L + remaining f u-room) ≤ target-room)
    (cert : 0 ≤ charge z (p*L) f u) :
    0 ≤ J (p*L) * (p*L - p*((L-f*u.v)/(1-f))) + K (p*L)*(U (p*L)-p*u.e) := by
  have fp : 0 < 1-f := by unfold H at fh; linarith
  have v : (L-f*u.v)/(1-f) ≤ u.y-u.r := by
    apply (div_le_iff₀ fp).mpr
    unfold remaining amount at le
    linarith only [le]
  have g : p*f*(u.v-u.y+u.r) ≤ p*L-p*((L-f*u.v)/(1-f)) := by
    have a : (1-f)*((L-f*u.v)/(1-f)) = L-f*u.v := by field_simp
    linarith only [mul_le_mul_of_nonneg_left v (mul_nonneg pp.le fl),congrArg (p*·) a]
  have t := lower_tangent z L p (amount f u) (L+remaining f u) zl zh pp pu wp low le budget
  rw [add_sub_cancel_left] at t
  obtain ⟨jp,kp⟩ := signs (p*L) wl wh
  unfold charge at cert
  linarith only [mul_nonneg pp.le cert,mul_le_mul_of_nonneg_left t kp.le,
    mul_le_mul_of_nonneg_left g jp]

end
end ClockAfter

open ClockAfter

theorem condorcet_clock_retired_anchor_price (z f L p a b c d : ℝ)
    (zl : 0 ≤ z) (zh : z ≤ 1) (fl : 0 ≤ f) (fh : f ≤ 21/50)
    (pp : 0 < p) (pu : p ≤ 1) (wl : 0 ≤ p*L) (wh : p*L ≤ 21/50)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c) (dl : 0 ≤ d) (tot : a+b+c+d=1) :
    let u := ClockAfter.mix a b c d (ClockAfter.zero z) (ClockAfter.one z)
      (ClockAfter.two z) (ClockAfter.three z)
    let W := L + (1-f)*(u.q+u.r)
    0 < W → W ≤ (1-f)*(u.q+u.y) + f*u.v →
    (p*W ≤ ClockAfter.target - (249/1000)*ClockAfter.room ∨
      p*(W-ClockAfter.room) ≤ ClockAfter.target-ClockAfter.room) →
    0 ≤ ClockAfter.J (p*L) * (p*L - p*((L-f*u.v)/(1-f))) +
      ClockAfter.K (p*L)*(ClockAfter.U (p*L)-p*u.e) := by
  intro u W wp hi fee
  exact ClockAfter.close z f L p u zl zh fl fh pp pu wl wh wp
    (ClockAfter.amount_low z f fl fh a b c d al bl cl dl tot) hi fee
    (ClockAfter.mixed zl zh wl wh fl fh al bl cl dl tot)
