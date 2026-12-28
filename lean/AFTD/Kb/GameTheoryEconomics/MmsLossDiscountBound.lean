import AFTD.Prelude

/-!
# mms_loss_discount_bound

Topic: fair_division   Node: 133eba3b6988

Provenance: helper lemma. IN-3127, OP-4106. For mms_half_winners_thirty_one_sixtieths. Refines the comparison of mms_half_winners_improved. The variance calculation builds on the concurrent weighted tournament argument in state/campaigns/subadditive_half_bundle_conditional_lottery_six_sevenths/retry.md.

On a finite probability space q with nonnegative costs c, let f(x,y,z) be a binary loss indicator for the pair (x,y) against z. It is at most each singleton loss, at most one of two opposite singletons loses, and the three cyclic pair losses sum to at most one. Suppose nonnegative s bounds each singleton expected win less cost plus expected loss times the cost capped at 3/5 and divided by 23/5. Suppose s also bounds each pair expected win less both costs. Then s plus expected cost is at least 31/60 and s plus twice expected cost is at least 2/3.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

namespace MmsDegree
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

private def tmean (q : X → ℝ) (S : Finset X) (f : X → ℝ) := ∑ x ∈ S, q x * f x

private lemma tmean_swap (q : X → ℝ) (S : Finset X) (a : X → X → ℝ) :
    tmean q S (fun x => tmean q S (a x)) =
      tmean q S (fun y => tmean q S (fun x => a x y)) := by
  simp only [tmean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

private lemma tmean_const (q : X → ℝ) (S : Finset X) (b : ℝ) :
    tmean q S (fun _ => b) = (∑ x ∈ S, q x) * b := by
  simp only [tmean,sum_mul]

private lemma tmean_add (q : X → ℝ) (S : Finset X) (f g : X → ℝ) :
    tmean q S (fun x => f x + g x) = tmean q S f + tmean q S g := by
  simp only [tmean,mul_add,sum_add_distrib]

private lemma tmean_sub (q : X → ℝ) (S : Finset X) (f g : X → ℝ) :
    tmean q S (fun x => f x - g x) = tmean q S f - tmean q S g := by
  simp only [tmean,mul_sub,sum_sub_distrib]

private lemma tmean_mul (q : X → ℝ) (S : Finset X) (b : ℝ) (f : X → ℝ) :
    tmean q S (fun x => b * f x) = b * tmean q S f := by
  unfold tmean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma tmean_mono {q : X → ℝ} (q0 : ∀ x, 0 ≤ q x) (S : Finset X)
    {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : tmean q S f ≤ tmean q S g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (q0 x)

private lemma tmean_pair (q : X → ℝ) (S : Finset X) (L : X → X → ℝ)
    (hs : ∀ x y, L x y + L y x = 1) :
    tmean q S (fun x => tmean q S (L x)) = (∑ x ∈ S, q x)^2/2 := by
  have h : tmean q S (fun x => tmean q S (fun y => L x y + L y x)) =
      (∑ x ∈ S, q x)^2 := by
    simp only [hs,tmean_const,mul_one,pow_two]
  simp only [tmean_add] at h
  rw [← tmean_swap q S L] at h
  linarith only [h]

lemma tournament_tail (q : X → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (L : X → X → ℝ) (h0 : ∀ x y, 0 ≤ L x y) (hs : ∀ x y, L x y + L y x = 1)
    (a : ℝ) :
    let F x := 1 - ∑ y, q y * L x y
    (∑ x, q x * F x) = 1/2 ∧ (∑ x, q x * max 0 (F x - a)) ≤ (1-a)^2/2 := by
  intro F
  constructor
  · change tmean q univ (fun x => 1 - tmean q univ (L x)) = 1/2
    rw [tmean_sub,tmean_const,tmean_pair q univ L hs,q1]
    norm_num
  let S := univ.filter fun x => a < F x
  have inner (x : X) : tmean q S (L x) ≤ tmean q univ (L x) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) fun y _ _ => mul_nonneg (q0 y) (h0 x y)
  calc
    _ = ∑ x ∈ S, q x * max 0 (F x - a) := by
      symm
      refine sum_subset (subset_univ S) fun x hx out => ?_
      have h : F x ≤ a := le_of_not_gt fun e => out (mem_filter.mpr ⟨hx,e⟩)
      rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    _ = tmean q S (fun x => F x - a) := by
      refine sum_congr rfl fun x hx => ?_
      rw [max_eq_right (sub_nonneg.mpr (mem_filter.mp hx).2.le)]
    _ ≤ tmean q S (fun x => (1-a) - tmean q S (L x)) := by
      refine tmean_mono q0 S fun x => ?_
      change 1 - tmean q univ (L x) - a ≤ _
      linarith only [inner x]
    _ = (∑ x ∈ S, q x) * (1-a) - (∑ x ∈ S, q x)^2/2 := by
      rw [tmean_sub,tmean_const,tmean_pair q S L hs]
    _ ≤ _ := by linarith only [sq_nonneg ((∑ x ∈ S, q x) - (1-a))]

lemma tournament_triangle (q : X → ℝ) (q0 : ∀ x, 0 ≤ q x)
    (L : X → X → ℝ) (hs : ∀ x y, L x y + L y x = 1)
    (d : X → X → X → ℝ) (sub : ∀ x y z, d x y z ≤ L x z)
    (tri : ∀ x y z, d x y z + d y z x + d z x y ≤ 1) (S : Finset X) :
    let p := ∑ x ∈ S, q x
    let f x := ∑ y, q y * L x y
    p^3/6 ≤ ∑ x ∈ S, q x * ∑ y ∈ S, q y * (f x - ∑ z, q z * d x y z) := by
  intro p f
  let R (a : X → X → X → ℝ) :=
    tmean q S (fun x => tmean q S (fun y => tmean q S (a x y)))
  have rot (a : X → X → X → ℝ) : R (fun x y z => a y z x) = R a := by
    unfold R
    rw [tmean_swap q S (fun x y => tmean q S (fun z => a y z x))]
    exact congrArg (tmean q S) (funext fun y =>
      tmean_swap q S (fun x z => a y z x))
  have three : 3 * R d ≤ p * (p * p) := by
    have h : tmean q S (fun x => tmean q S (fun y => tmean q S
        (fun z => d x y z + d y z x + d z x y))) ≤
        tmean q S (fun _ => tmean q S (fun _ => tmean q S (fun _ => 1))) :=
      tmean_mono q0 S fun x => tmean_mono q0 S fun y => tmean_mono q0 S fun z => tri x y z
    simp only [tmean_add,tmean_const,mul_one] at h
    change R d + R (fun x y z => d y z x) + R (fun x y z => d z x y) ≤ p * (p * p) at h
    rw [rot (fun x y z => d y z x),rot d] at h
    linarith only [h]
  have inner (x y : X) : tmean q S (L x) - tmean q S (d x y) ≤
      tmean q univ (L x) - tmean q univ (d x y) := by
    rw [← tmean_sub,← tmean_sub]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S) fun z _ _ =>
      mul_nonneg (q0 z) (sub_nonneg.mpr (sub x y z))
  calc
    p^3/6 ≤ p * (p^2/2) - R d := by linarith only [three]
    _ = tmean q S (fun x => tmean q S (fun y => tmean q S (L x) - tmean q S (d x y))) := by
      simp only [tmean_sub,tmean_const]
      rw [tmean_mul,tmean_pair q S L hs]
    _ ≤ _ := tmean_mono q0 S fun x => tmean_mono q0 S fun y => inner x y

end
end MmsDegree


namespace MmsDegree
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

set_option maxHeartbeats 1600000 in
lemma tournament_gain (q : X → ℝ) (q0 : ∀ x, 0 ≤ q x)
    (L : X → X → ℝ) (h0 : ∀ x y, 0 ≤ L x y)
    (hs : ∀ x y, L x y + L y x = 1)
    (d : X → X → X → ℝ) (sub : ∀ x y z, d x y z ≤ L x z * L y z)
    (S : Finset X) (a : ℝ) :
    let p := ∑ x ∈ S, q x
    let f (x : X) := ∑ y, q y * L x y
    p^3/4 - ∑ x ∈ S, q x * (f x - a)^2 ≤
      ∑ x ∈ S, q x * ∑ y ∈ S, q y * (f x - ∑ z, q z * d x y z) := by
  intro p f
  let r (x : X) := ∑ y ∈ S, q y * L x y
  let B (x : X) := f x - r x + p/2 - a
  let chain (x y : X) := ∑ z ∈ S, q z * (L x z * L z y)
  have upper (x y : X) : L x y ≤ 1 := by linarith only [hs x y, h0 y x]
  have incoming (x : X) : ∑ y ∈ S, q y * L y x = p - r x := by
    calc
      _ = ∑ y ∈ S, (q y - q y * L x y) := by
        refine sum_congr rfl fun y _ => ?_
        rw [show L y x = 1 - L x y by linarith only [hs x y]]
        ring
      _ = _ := by rw [sum_sub_distrib]
  have outside (x : X) : ∑ z ∈ Sᶜ, q z * L x z = f x - r x := by
    have eq : r x + (∑ z ∈ Sᶜ, q z * L x z) = f x :=
      sum_add_sum_compl S (fun z => q z * L x z)
    linarith only [eq]
  -- Credit the outside gain in the direction weighted by the reverse edge.
  have point (x y z : X) : L y x * (L x z - L y z) ≤ L x z * L z y := by
    by_cases h : L x z ≤ L y z
    · exact (mul_nonpos_of_nonneg_of_nonpos (h0 y x) (sub_nonpos.mpr h)).trans
        (mul_nonneg (h0 x z) (h0 z y))
    calc
      _ ≤ L x z - L y z := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (upper y x) (sub_nonneg.mpr (le_of_not_ge h))
      _ ≤ _ := by
        rw [show L z y = 1 - L y z by linarith only [hs y z]]
        rw [mul_sub, mul_one]
        refine sub_le_sub le_rfl ?_
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (upper x z) (h0 y z)
  have pair (x y : X) : chain x y + L y x * (B x - B y) ≤
      f x - ∑ z, q z * d x y z := by
    calc
      _ ≤ chain x y + ∑ z ∈ Sᶜ, q z * (L x z * L z y) := by
        refine add_le_add le_rfl ?_
        calc
          _ = L y x * ((∑ z ∈ Sᶜ, q z * L x z) - ∑ z ∈ Sᶜ, q z * L y z) := by
            rw [outside x, outside y]
            dsimp only [B]
            ring
          _ = ∑ z ∈ Sᶜ, q z * (L y x * (L x z - L y z)) := by
            rw [← sum_sub_distrib, mul_sum]
            refine sum_congr rfl fun z _ => ?_
            ring
          _ ≤ _ := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (point x y z) (q0 z)
      _ = ∑ z, q z * (L x z * L z y) :=
        sum_add_sum_compl S (fun z => q z * (L x z * L z y))
      _ ≤ ∑ z, q z * (L x z - d x y z) := by
        refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (q0 z)
        rw [show L z y = 1 - L y z by linarith only [hs y z]]
        rw [mul_sub, mul_one]
        exact sub_le_sub le_rfl (sub x y z)
      _ = _ := by simp only [f, mul_sub, sum_sub_distrib]
  have row (x : X) : ∑ y ∈ S, q y * chain x y = ∑ z ∈ S, q z * (L x z * r z) := by
    simp only [chain, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp only [r, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    ring
  have inner : (∑ x ∈ S, q x * ∑ y ∈ S, q y * chain x y) =
      ∑ x ∈ S, q x * (r x * (p - r x)) := by
    simp only [row, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    rw [← incoming z]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring
  have left (x : X) : ∑ y ∈ S, q y * (L y x * B x) = (p - r x) * B x := by
    rw [← incoming x, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    ring
  have right : (∑ x ∈ S, q x * ∑ y ∈ S, q y * (L y x * B y)) =
      ∑ x ∈ S, q x * (r x * B x) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    simp only [r, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    ring
  have cross : (∑ x ∈ S, q x * ∑ y ∈ S, q y * (L y x * (B x - B y))) =
      ∑ x ∈ S, q x * ((p - 2*r x) * B x) := by
    simp only [mul_sub, sum_sub_distrib]
    rw [right, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [left x]
    ring
  have constant : p^3/4 = ∑ x ∈ S, q x * (p^2/4) := by
    rw [← sum_mul]
    change p^3/4 = p * (p^2/4)
    ring
  calc
    _ ≤ ∑ x ∈ S, q x * (r x * (p - r x) + (p - 2*r x) * B x) := by
      rw [constant, ← sum_sub_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (q0 x)
      calc
        _ = (r x * (p - r x) + (p - 2*r x) * B x) - (B x)^2 := by
          dsimp only [B]
          ring
        _ ≤ _ := sub_le_self _ (sq_nonneg _)
    _ = ∑ x ∈ S, q x * ∑ y ∈ S, q y * (chain x y + L y x * (B x - B y)) := by
      simp only [mul_add, sum_add_distrib]
      rw [inner, cross]
    _ ≤ _ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (q0 x)
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (pair x y) (q0 y)

end
end MmsDegree


namespace MmsDegree
noncomputable section

def Q (t y : ℝ) := (t/2-y-(y-21/100*t)^2/(63/100*t))/2
end
end MmsDegree
namespace MmsDegree
noncomputable section

def sqTest (A B C l r : ℝ) : Prop :=
  0 ≤ A + B*l + C*l^2 ∧ 0 ≤ A + B*r + C*r^2 ∧ C ≤ 0

lemma sq_ok {A B C l r y : ℝ} (h : sqTest A B C l r) (hl : l ≤ y) (hr : y ≤ r) :
    0 ≤ A + B*y + C*y^2 := by
  rcases h with ⟨a,b,c⟩
  by_cases h : 0 ≤ B + C*(y+l)
  · linarith only [a,mul_nonneg (sub_nonneg.mpr hl) h]
  · have v : B + C*(y+r) ≤ 0 := by
      linarith only [not_le.mp h, mul_nonpos_of_nonpos_of_nonneg c
        (sub_nonneg.mpr (hl.trans hr))]
    linarith only [b,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) v]

def rect (A B C D E l r L H : ℝ) : Prop :=
  sqTest (A+D*L) (B+D+E*L) (C+E) l r ∧
  sqTest (A+D*H) (B+D+E*H) (C+E) l r

lemma rect_ok {A B C D E l r L H x y : ℝ} (h : rect A B C D E l r L H)
    (hl : l ≤ y) (hr : y ≤ r) (hL : y+L ≤ x) (hH : x ≤ y+H) :
    0 ≤ A + B*y + C*y^2 + D*x + E*x*y := by
  rcases le_total 0 (D+E*y) with z|z
  · linarith only [sq_ok h.1 hl hr,mul_nonneg z (sub_nonneg.mpr hL)]
  · linarith only [sq_ok h.2 hl hr,mul_nonpos_of_nonpos_of_nonneg z (sub_nonneg.mpr hH)]

-- A lower bound on the discounted part e, of the form y*(R-S*x).
def rectTest (l r L H R S u v w b N : ℝ) : Prop :=
  rect (u*Q (1/5) 0+v*Q (46/100) 0+w*Q (71/100) 0-b/2-N)
    ((1-u-v-w)*R-(u+v+w)/6)
    (-(u/(2*(63/100)*(1/5))+v/(2*(63/100)*(46/100))+w/(2*(63/100)*(71/100))))
    b (-(1-u-v-w)*S) l r L H

def layer (u v w b y e x : ℝ) :=
  e + u*max 0 (Q (1/5) y-e) + v*max 0 (Q (46/100) y-e) + w*max 0 (Q (71/100) y-e) +
    b*(x-1/2)

lemma layer_rect {l r L H R S u v w b N x y e : ℝ}
    (test : rectTest l r L H R S u v w b N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w ≤ 1)
    (hl : l ≤ y) (hr : y ≤ r) (hL : y+L ≤ x) (hH : x ≤ y+H)
    (he : y*(R-S*x) ≤ e) :
    N ≤ layer u v w b y e x := by
  have t := rect_ok test hl hr hL hH
  have q (k : ℝ) := le_max_right (0:ℝ) (Q k y-e)
  have a := mul_le_mul_of_nonneg_left (q (1/5)) hu
  have c := mul_le_mul_of_nonneg_left (q (46/100)) hv
  have d := mul_le_mul_of_nonneg_left (q (71/100)) hw
  have f := mul_le_mul_of_nonneg_left he (show 0 ≤ 1-u-v-w by linarith only [hs])
  unfold layer
  unfold Q at *
  linear_combination t+a+c+d+f

def tang (m : ℝ) := (23/5)/(18/5+m)^2
def offs (m : ℝ) := (1-m)/(18/5+m)+tang m*m

lemma tangent {x y e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : y*(1-x) ≤ e*(18/5+x)) (m : ℝ) (hm : 0 ≤ m) :
    y*(offs m-tang m*x) ≤ e := by
  apply le_of_mul_le_mul_right _ (show 0 < 18/5+x by positivity)
  refine le_trans ?_ he
  have pos : 0 < (18/5+m)^2 := by positivity
  apply le_of_mul_le_mul_right _ pos
  unfold offs tang
  have eq : (y*(1-x))*(18/5+m)^2 -
      y*((1-m)/(18/5+m)+(23/5)/(18/5+m)^2*m - (23/5)/(18/5+m)^2*x) *
        (18/5+x) * (18/5+m)^2 = 23/5*y*(x-m)^2 := by
    field_simp
    ring
  apply sub_nonneg.mp
  rw [eq]
  positivity

def strip (l r L H u v w b N : ℝ) :=
  let m := (l+r+L+H)/2
  rectTest l r L H (offs m) (tang m) u v w b N

lemma layer_strip {l r L H u v w b N x y e : ℝ}
    (test : strip l r L H u v w b N)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u+v+w ≤ 1)
    (hl : l ≤ y) (hr : y ≤ r) (hL : y+L ≤ x) (hH : x ≤ y+H)
    (h0 : 0 ≤ l) (h1 : 0 ≤ L) (he : y*(1-x) ≤ e*(18/5+x)) :
    N ≤ layer u v w b y e x := by
  have hy := h0.trans hl
  have hx := (add_nonneg hy h1).trans hL
  exact layer_rect test hu hv hw hs hl hr hL hH
    (tangent hx hy he _ (by linarith only [h0,h1,hl,hr,hL,hH]))

def target (u v w h a : ℝ) :=
  1/60 + u*(1/5)^2/8 + v*(46/100)^2/8 + w*(71/100)^2/8 + a*(1-h)^2/2

def lastTest (R H h a b N : ℝ) : Prop :=
  R+H ≤ h ∧ h ≤ 1 ∧ b ≤ R * tang (R+H) ∧
  N ≤ R*((1-(R+H))/(18/5+(R+H))) + b*(R+H-1/2) ∧
  sqTest (-H-(N+b/2)*(18/5)) (1+H-N-b/2+b*(18/5)) (b-1) (R+H) h ∧
  sqTest (-H-(N+b/2+a*h)*(18/5)) (1+H-N-b/2-a*h+(b+a)*(18/5)) (b+a-1) h 1

lemma last_ok {R H h a b N x y e : ℝ} (test : lastTest R H h a b N)
    (hR : 0 ≤ R) (hH : 0 ≤ H) (ha : 0 ≤ a)
    (hr : R ≤ y) (hx : 0 ≤ x) (hx1 : x ≤ 1) (xy : x ≤ y+H)
    (he : y*(1-x) ≤ e*(18/5+x)) :
    N ≤ e + b*(x-1/2) + a*max 0 (x-h) := by
  rcases test with ⟨_,_,slope,hh,lo,hi⟩
  have pos : 0 < 18/5+x := by positivity
  have alt := (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hx1)).trans he
  have plus := mul_nonneg ha (le_max_left (0:ℝ) (x-h))
  rcases le_total x (R+H) with hxh|hxh
  · have t := tangent hx hR alt (R+H) (add_nonneg hR hH)
    unfold offs at t
    linarith only [hh,t,plus,mul_nonneg (sub_nonneg.mpr slope) (sub_nonneg.mpr hxh)]
  have w := (mul_le_mul_of_nonneg_right
    (show x-H ≤ y by linarith only [xy]) (sub_nonneg.mpr hx1)).trans he
  rcases le_total x h with h'|h'
  · refine le_add_of_le_of_nonneg ?_ plus
    apply le_of_mul_le_mul_right _ pos
    linarith only [w,sq_ok lo hxh h']
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha))
  apply le_of_mul_le_mul_right _ pos
  linarith only [w,sq_ok hi h' hx1]

def capTest (h a b N : ℝ) : Prop :=
  N ≤ 3/23-b/2 ∧ N ≤ 3/23*(1-h)+b*(h-1/2) ∧ N ≤ b/2+a*(1-h)

lemma cap_ok {h a b N x e : ℝ} (test : capTest h a b N)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hx1 : x ≤ 1) (he : 3/23*(1-x) ≤ e) :
    N ≤ e + b*(x-1/2) + a*max 0 (x-h) := by
  rcases test with ⟨p,q,r⟩
  have d := mul_nonneg ha (le_max_left (0:ℝ) (x-h))
  have g := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (x-h)) ha
  rcases le_total (3/23) b with l|l
  · linarith only [he,p,d,mul_nonneg (sub_nonneg.mpr l) hx]
  rcases le_total x h with t|t
  · linarith only [he,q,d,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)]
  rcases le_total (3/23) (a+b) with s|s
  · linarith only [he,q,g,mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr t)]
  linarith only [he,r,g,mul_nonneg (sub_nonneg.mpr s) (sub_nonneg.mpr hx1)]

def valid (L H j k r h u v w a b : ℝ) : Prop :=
  let N := target u v w h a
  0 ≤ L ∧ 0 ≤ H ∧ 0 ≤ j ∧ 0 ≤ k ∧ 0 ≤ r ∧
  0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w ≤ 1 ∧ 0 ≤ a ∧ 0 ≤ b ∧
  N ≤ 8/100 - b/2 ∧
  capTest h a b N ∧
  rectTest (-8/100) 0 L H (-1) 0 u v w b N ∧
  strip 0 j L H u v w b N ∧ strip j k L H 0 v w b N ∧
  strip k r L H 0 0 w b N ∧ lastTest r H h a b N

lemma bounds {L H j k r h u v w a b s : ℝ}
    (test : valid L H j k r h u v w a b) (ls : L ≤ s) (sh : s ≤ H) :
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ a ∧
    ∀ x c : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ c → x - c + min (3/5) c / (23/5) * (1-x) ≤ s →
    let y := x-s
    let e := c-y
    target u v w h a ≤ e + u*max 0 (Q (1/5) y - e) + v*max 0 (Q (46/100) y - e) +
      w*max 0 (Q (71/100) y - e) + a*max 0 (x-h) + b*(x-1/2) := by
  dsimp only [valid] at test
  rcases test with ⟨pL,pH,pj,pk,pr,pu,pv,pw,sw,pa,pb,small,ct,neg,t0,t1,t2,t3⟩
  refine ⟨pu,pv,pw,pa,?_⟩
  intro x c x0 x1 c0 hpay y e
  have l : y+L ≤ x := by unfold y; linarith
  have z : x ≤ y+H := by unfold y; linarith
  have X := mul_nonneg pu (le_max_left (0:ℝ) (Q (1/5) y - e))
  have Y := mul_nonneg pv (le_max_left (0:ℝ) (Q (46/100) y - e))
  have Z := mul_nonneg pw (le_max_left (0:ℝ) (Q (71/100) y - e))
  have W := mul_nonneg pa (le_max_left (0:ℝ) (x-h))
  rcases le_total (3/5) c with hc|hc
  · rw [min_eq_left hc] at hpay
    have e0 : 3/23*(1-x) ≤ e := by unfold e y; linarith only [hpay]
    linarith only [X,Y,Z,cap_ok ct pa x0 x1 e0]
  rw [min_eq_right hc] at hpay
  have he : y*(1-x) ≤ e*(18/5+x) := by unfold e y; linarith only [hpay]
  rcases le_total y (-8/100) with h0|h0
  · have ec : -y ≤ e := by unfold e; linarith only [c0]
    linarith only [h0,small,X,Y,Z,W,ec,mul_nonneg pb x0]
  rcases le_total y 0 with h1|h1
  · have m := layer_rect neg pu pv pw sw h0 h1 l z
      (show y*(-1-0*x) ≤ e by unfold e; linarith only [c0])
    unfold layer at m
    linarith only [W,m]
  rcases le_total y j with h2|h2
  · have m := layer_strip t0 pu pv pw sw h1 h2 l z le_rfl pL he
    unfold layer at m
    linarith only [W,m]
  rcases le_total y k with h3|h3
  · have m := layer_strip t1 le_rfl pv pw (by linarith only [pu,sw]) h2 h3 l z pj pL he
    unfold layer at m
    linarith only [W,m,X]
  rcases le_total y r with h4|h4
  · have m := layer_strip t2 le_rfl le_rfl pw (by linarith only [pu,pv,sw]) h3 h4 l z pk pL he
    unfold layer at m
    linarith only [W,m,X,Y]
  linarith only [X,Y,Z,last_ok t3 pr pH pa h4 x0 x1 z he]

set_option maxHeartbeats 3600000 in
lemma cert0 : valid 0 (1500/10000) (731/10000) (1586/10000) (2832/10000) (7200/10000) (1290/10000) (1263/10000) (1212/10000) (1305/10000) 0 := by
  norm_num [valid,capTest,lastTest,strip,rectTest,rect,sqTest,offs,tang,target,Q]

set_option maxHeartbeats 3600000 in
lemma cert1 : valid (1500/10000) (2550/10000) (676/10000) (1646/10000) (2622/10000) (7757/10000) (1803/10000) (1061/10000) (1196/10000) (1034/10000) (157/10000) := by
  norm_num [valid,capTest,lastTest,strip,rectTest,rect,sqTest,offs,tang,target,Q]

set_option maxHeartbeats 3600000 in
lemma cert2 : valid (2550/10000) (3000/10000) (700/10000) (1667/10000) (2672/10000) (8768/10000) (1571/10000) (1242/10000) (1355/10000) (905/10000) (384/10000) := by
  norm_num [valid,capTest,lastTest,strip,rectTest,rect,sqTest,offs,tang,target,Q]

set_option maxHeartbeats 3600000 in
lemma cert3 : valid (3000/10000) (3667/10000) (714/10000) (1703/10000) (2675/10000) (8181/10000) (1667/10000) (1164/10000) (1775/10000) 0 (673/10000) := by
  norm_num [valid,capTest,lastTest,strip,rectTest,rect,sqTest,offs,tang,target,Q]

lemma scalar_cert (s : ℝ) (hs : 0 ≤ s) (h' : s ≤ 11/30) :
    ∃ u v w h a b : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ a ∧
      ∀ x c : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ c → x - c + min (3/5) c / (23/5) * (1-x) ≤ s →
      let y := x-s
      let e := c-y
      1/60 + u*(1/5)^2/8 + v*(46/100)^2/8 + w*(71/100)^2/8 + a*(1-h)^2/2 ≤
        e + u*max 0 (Q (1/5) y - e) + v*max 0 (Q (46/100) y - e) +
          w*max 0 (Q (71/100) y - e) + a*max 0 (x-h) + b*(x-1/2) := by
  rcases le_total s (1500/10000) with t0|t0
  · exact ⟨_,_,_,_,_,_,bounds cert0 hs t0⟩
  rcases le_total s (2550/10000) with t1|t1
  · exact ⟨_,_,_,_,_,_,bounds cert1 t0 t1⟩
  rcases le_total s (3000/10000) with t2|t2
  · exact ⟨_,_,_,_,_,_,bounds cert2 t1 t2⟩
  exact ⟨_,_,_,_,_,_,bounds cert3 t2 (by linarith only [h'])⟩
end
end MmsDegree

namespace MmsDegree
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

set_option maxHeartbeats 1600000 in
lemma cut_bound (q : X → ℝ) (q0 : ∀ x, 0 ≤ q x)
    (L : X → X → ℝ) (h0 : ∀ x y, 0 ≤ L x y) (hs : ∀ x y, L x y + L y x = 1)
    (d : X → X → X → ℝ) (sub : ∀ x y z, d x y z ≤ L x z * L y z)
    (tri : ∀ x y z, d x y z + d y z x + d z x y ≤ 1) (s : ℝ) (c : X → ℝ)
    (dbl : ∀ x y, 1 - (∑ z, q z * d x y z) - c x - c y ≤ s) (t : ℝ) (ht : 0 < t) :
    let Y x := 1 - (∑ z, q z * L x z) - s
    (∑ x, q x * max 0 (Q t (Y x) - (c x - Y x))) ≤ t^2/8 := by
  intro Y
  let w (x : X) := Q t (Y x) - (c x - Y x)
  let S := univ.filter fun x => 0 < w x
  let p := ∑ x ∈ S, q x
  let f (x : X) := ∑ z, q z * L x z
  let g := ∑ x ∈ S, q x * ∑ y ∈ S, q y * (f x - ∑ z, q z * d x y z)
  let H := ∑ x ∈ S, q x * (2 * c x - Y x)
  let r := 63/100*t
  let dev (x : X) := (Y x - 21/100*t)^2
  let D := ∑ x ∈ S, q x * (dev x / r)
  have restricted : (∑ x, q x * max 0 (w x)) = ∑ x ∈ S, q x * w x := by
    calc
      _ = ∑ x ∈ S, q x * max 0 (w x) := by
        symm
        refine sum_subset (subset_univ S) fun x hx out => ?_
        have h : w x ≤ 0 := le_of_not_gt fun e => out (mem_filter.mpr ⟨hx,e⟩)
        rw [max_eq_left h,mul_zero]
      _ = _ := by
        refine sum_congr rfl fun x hx => ?_
        rw [max_eq_right (mem_filter.mp hx).2.le]
  change (∑ x, q x * max 0 (w x)) ≤ t^2/8
  rw [restricted]
  have p0 : 0 ≤ p := sum_nonneg fun x _ => q0 x
  rcases p0.eq_or_lt with hz|hp
  · have z : (∑ x ∈ S, q x * w x) = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have hx' : q x ≤ p := single_le_sum (f:=q) (fun y _ => q0 y) hx
      rw [le_antisymm (hx'.trans hz.ge) (q0 x),zero_mul]
    rw [z]
    positivity
  have rp : 0 < r := by unfold r; positivity
  have D0 : 0 ≤ D := sum_nonneg fun x _ =>
    mul_nonneg (q0 x) (div_nonneg (sq_nonneg _) rp.le)
  have upper : g ≤ p * H := by
    calc
      _ ≤ ∑ x ∈ S, q x * ∑ y ∈ S, q y * ((c x - Y x) + c y) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (q0 x)
        refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (q0 y)
        change f x - (∑ z, q z * d x y z) ≤ c x - (1 - f x - s) + c y
        linarith only [dbl x y]
      _ = p * H := by
        change tmean q S (fun x => tmean q S (fun y => (c x - Y x) + c y)) =
          p * tmean q S (fun x => 2 * c x - Y x)
        simp only [tmean_add,tmean_const,tmean_mul,tmean_sub,p]
        ring
  have lower : p * (p*t/2 - t^2/4 - D) ≤ g := by
    rcases le_total p r with small|large
    · have one (x y z) : d x y z ≤ L x z := by
        have yl : L y z ≤ 1 := by linarith only [hs y z,h0 z y]
        exact (sub x y z).trans (mul_le_of_le_one_right (h0 x z) yl)
      have tr : p^3/6 ≤ g := tournament_triangle q q0 L hs d one tri S
      have point : p*t/2 - t^2/4 - D ≤ p^2/6 := by
        unfold r at small
        have z : 0 ≤ 237/100*t - p := by linarith only [small,ht]
        linarith only [mul_nonneg (sub_nonneg.mpr small) z,sq_nonneg t,D0]
      linarith only [mul_le_mul_of_nonneg_left point hp.le,tr]
    · have variance : (∑ x ∈ S, q x * (f x - (1-s-21/100*t))^2) = r * D := by
        unfold D
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_left_comm r, mul_div_cancel₀ _ rp.ne']
        change q x * (f x - (1-s-21/100*t))^2 = q x * (1 - f x - s - 21/100*t)^2
        ring
      have vg : p^3/4 - r * D ≤ g := by
        rw [← variance]
        exact tournament_gain q q0 L h0 hs d sub S (1-s-21/100*t)
      linarith only [vg,mul_nonneg hp.le (sq_nonneg (t-p)),mul_nonneg (sub_nonneg.mpr large) D0]
  have bound := le_of_mul_le_mul_left (lower.trans upper) hp
  have eq : 2 * (∑ x ∈ S, q x * w x) = p * (t/2) - H - D := by
    unfold p H D
    rw [mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold w Q dev r
    ring
  linarith only [eq,bound]

end
end MmsDegree

namespace MmsDegree
open Finset
open scoped Classical
noncomputable section
variable {X : Type} [Fintype X]

set_option maxHeartbeats 2400000 in
lemma local_gain (q c : X → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (hc : ∀ x, 0 ≤ c x) (f : X → X → X → ℝ)
    (pair : ∀ x y, f x x y + f y y x ≤ 1) (le : ∀ x z y, f x z y ≤ f x x y)
    (tri : ∀ x y z, f x y z + f y z x + f z x y ≤ 1)
    (bit : ∀ x y z, f x y z = 0 ∨ f x y z = 1)
    (le' : ∀ x z y, f x z y ≤ f z z y)
    (s : ℝ) (sp : 0 ≤ s)
    (single : ∀ x, 1 - (∑ z, q z * f x x z) - c x +
      min (3/5) (c x) / (23/5) * (∑ z, q z * f x x z) ≤ s)
    (dbl : ∀ x y, 1 - (∑ z, q z * f x y z) - c x - c y ≤ s) :
    31/60 ≤ s + ∑ x, q x * c x ∧ 2/3 ≤ s + 2 * ∑ x, q x * c x := by
  let L (x y : X) := (1 + f x x y - f y y x)/2
  have dom (x y : X) : f x x y ≤ L x y := by
    unfold L
    linarith only [pair x y]
  have h0 (x y : X) : 0 ≤ L x y := by
    apply le_trans _ (dom x y)
    rcases bit x x y with he|he <;> simp [he]
  have hs (x y : X) : L x y + L y x = 1 := by unfold L; ring
  have h1 (x y : X) : L x y ≤ 1 := by linarith only [hs x y, h0 y x]
  have first (x y z : X) : f x y z ≤ L x z := (le x y z).trans (dom x z)
  have prod (x y z : X) : f x y z ≤ L x z * L y z := by
    rcases bit x y z with he|he
    · rw [he]
      exact mul_nonneg (h0 _ _) (h0 _ _)
    have hx : 1 ≤ L x z := he ▸ first x y z
    have hy : 1 ≤ L y z := he ▸ (le' x y z).trans (dom y z)
    rw [he]
    simpa only [one_mul] using mul_le_mul hx hy zero_le_one (h0 x z)
  let F (x : X) := 1 - ∑ y, q y * L x y
  have tail (h : ℝ) : tmean q univ F = 1/2 ∧
      tmean q univ (fun x => max 0 (F x - h)) ≤ (1-h)^2/2 :=
    tournament_tail q q0 q1 L h0 hs h
  have mean := (tail 0).1
  have two : 2/3 ≤ s + 2 * tmean q univ c := by
    have low : (∑ x, q x)^3/6 ≤ ∑ x, q x * ∑ y, q y *
        ((∑ z, q z * L x z) - ∑ z, q z * f x y z) :=
      tournament_triangle q q0 L hs f first tri univ
    rw [q1] at low
    have bound : (1:ℝ)^3/6 ≤ tmean q univ (fun x => tmean q univ
        (fun y => (s + c x - F x) + c y)) := by
      refine low.trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (q0 x))
      refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (q0 y)
      unfold F
      linarith only [dbl x y]
    simp only [tmean_add,tmean_sub,tmean_const,q1,one_mul,mean] at bound
    linarith only [bound]
  refine ⟨?_,two⟩
  change 31/60 ≤ s + tmean q univ c
  by_cases small : s ≤ 11/30
  swap
  · linarith only [two,small]
  have F0 (x : X) : 0 ≤ F x := by
    apply sub_nonneg.mpr
    calc
      _ ≤ ∑ y, q y * 1 := sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h1 x y) (q0 y)
      _ = 1 := by simpa only [mul_one] using q1
  have F1 (x : X) : F x ≤ 1 :=
    sub_le_self _ (sum_nonneg fun y _ => mul_nonneg (q0 y) (h0 x y))
  have fee (x : X) : F x - c x + min (3/5) (c x) / (23/5) * (1-F x) ≤ s := by
    have order : (∑ z, q z * f x x z) ≤ 1 - F x := by
      unfold F
      rw [sub_sub_cancel]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (dom x z) (q0 z)
    have coef : min (3/5) (c x) / (23/5) ≤ 1 := by
      linarith only [min_le_left (3/5 : ℝ) (c x)]
    have good := mul_nonneg (sub_nonneg.mpr coef) (sub_nonneg.mpr order)
    refine le_trans ?_ (single x)
    rw [← sub_nonneg]
    convert good using 1 <;> ring
  obtain ⟨u,v,w,h,a,b,hu,hv,hw,ha,cert⟩ := scalar_cert s sp small
  let E (x : X) := c x - (F x - s)
  let R (t : ℝ) (x : X) := max 0 (Q t (F x - s) - E x)
  have cut (t : ℝ) (ht : 0 < t) : tmean q univ (R t) ≤ t^2/8 :=
    cut_bound q q0 L h0 hs f prod tri s c dbl t ht
  have total : tmean q univ (fun _ =>
      1/60 + u*(1/5)^2/8 + v*(46/100)^2/8 + w*(71/100)^2/8 + a*(1-h)^2/2) ≤
      tmean q univ (fun x => E x + u * R (1/5) x + v * R (46/100) x +
        w * R (71/100) x + a * max 0 (F x - h) + b * (F x - 1/2)) :=
    tmean_mono q0 univ fun x => cert (F x) (c x) (F0 x) (F1 x) (hc x) (fee x)
  have excess : tmean q univ E = tmean q univ c - (1/2 - s) := by
    unfold E
    rw [tmean_sub,tmean_sub,tmean_const,q1,one_mul,mean]
  simp only [tmean_add,tmean_sub,tmean_mul,tmean_const,q1,one_mul,mean,excess] at total
  linarith only [total, mul_le_mul_of_nonneg_left (cut (1/5) (by norm_num)) hu,
    mul_le_mul_of_nonneg_left (cut (46/100) (by norm_num)) hv,
    mul_le_mul_of_nonneg_left (cut (71/100) (by norm_num)) hw,
    mul_le_mul_of_nonneg_left (tail h).2 ha]

end
end MmsDegree

theorem mms_loss_discount_bound {X : Type} [Fintype X] (q c : X → ℝ) (q0 : ∀ x, 0 ≤ q x) (q1 : ∑ x, q x = 1)
    (hc : ∀ x, 0 ≤ c x) (f : X → X → X → ℝ)
    (pair : ∀ x y, f x x y + f y y x ≤ 1) (le : ∀ x z y, f x z y ≤ f x x y)
    (tri : ∀ x y z, f x y z + f y z x + f z x y ≤ 1)
    (bit : ∀ x y z, f x y z = 0 ∨ f x y z = 1)
    (le' : ∀ x z y, f x z y ≤ f z z y)
    (s : ℝ) (sp : 0 ≤ s)
    (single : ∀ x, 1 - (∑ z, q z * f x x z) - c x +
      min (3/5) (c x) / (23/5) * (∑ z, q z * f x x z) ≤ s)
    (dbl : ∀ x y, 1 - (∑ z, q z * f x y z) - c x - c y ≤ s) :
    31/60 ≤ s + ∑ x, q x * c x ∧ 2/3 ≤ s + 2 * ∑ x, q x * c x := by
  exact MmsDegree.local_gain q c q0 q1 hc f pair le tri bit le' s sp single dbl
