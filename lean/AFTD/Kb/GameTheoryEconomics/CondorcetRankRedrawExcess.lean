import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankHighSaturationObstruction
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# condorcet_rank_redraw_excess

Topic: social_choice   Node: bdcd9800cd5a

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/fixed_redraw.md.

On a grid with bin mass h let A be a conditional input profile and Y the output of a saturated uniform transition at shared maximum x of two uniform ranks. At a bin i whose input mass divided by h is at least one, mix Y with a uniform redraw of probability rho, giving Z. For a profile F and weights f write E(F,f) for the sum over x above i of the probability of x times f(x) times the conditional increment of F at i divided by h. Put S(x)=4 Z_x(x) cubed and let M sum a function against the probabilities on x above i. Then for every nonnegative f, E(Z to the fourth,f) is at most rho times M(fS) plus one minus rho divided by the input density times E(A,fS). If Z_x(i+1) is at most c for x at most i, E(Z to the fourth,1) is at least rho times the difference between 4.32 times (ih minus ((i+1)h) squared times c) and 1.728 times (one minus ((i+1)h) squared).
-/

open RankHigh Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500
namespace RankCooling
noncomputable section

def mix (h ρ : ℝ) (Y : RankHigh.Profile) : RankHigh.Profile :=
  fun x j => ρ*RankHigh.point h j+(1-ρ)*Y x j
def weightedTail (n i : ℕ) (h : ℝ) (f : ℕ → ℝ) :=
  ∑ x ∈ Ico (i+1) n, RankHigh.prob h x*f x
def extra (n i : ℕ) (h : ℝ) (A : RankHigh.Profile) (f : ℕ → ℝ) :=
  weightedTail n i h (fun x => f x*(RankHigh.delta A x i/h))
def slope (h ρ : ℝ) (Y : RankHigh.Profile) (f : ℕ → ℝ) :=
  fun x => f x*(4*mix h ρ Y x x^3)
def shape (i : ℕ) (h : ℝ) (A : RankHigh.Profile) (s g : ℝ) : Prop :=
  (∀ x < i, RankHigh.delta A x i=h*s) ∧ RankHigh.delta A i i=g
def density (n : ℕ) (h : ℝ) (A : RankHigh.Profile) (i : ℕ) := RankHigh.mass n h A i / h

variable {n i : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile}

lemma diff_mix (x j : ℕ) :
    RankHigh.delta (mix h ρ Y) x j = ρ*h+(1-ρ)*RankHigh.delta Y x j := by
  simp only [RankHigh.delta,mix,RankHigh.point_step]
  ring

lemma full_mix (sat : RankHigh.Saturates n h A Y) (full : (n:ℝ)*h=1) (x : ℕ) (xn : x<n) :
    mix h ρ Y x n=1 := by rw [mix,RankHigh.point,full,sat.full x xn];ring

lemma pos_mix (hh : 0<h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (sat : RankHigh.Saturates n h A Y) (x j : ℕ) (xn : x<n) (jn : j ≤ n) :
    0 ≤ mix h ρ Y x j :=
  add_nonneg (mul_nonneg hp (RankHigh.point_nn hh _)) (mul_nonneg (sub_nonneg.mpr hr) (sat.pos x xn j jn))

lemma monotone_mix (hh : 0<h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (sat : RankHigh.Saturates n h A Y) (x : ℕ) (xn : x<n) (i j : ℕ) (ij : i ≤ j) (jn : j ≤ n) :
    mix h ρ Y x i ≤ mix h ρ Y x j := by
  induction j,ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j ij ih =>
    refine le_trans (ih (by omega)) (sub_nonneg.mp ?_)
    change 0 ≤ RankHigh.delta (mix h ρ Y) x j
    rw [diff_mix]
    exact add_nonneg (mul_nonneg hp hh.le) (mul_nonneg (sub_nonneg.mpr hr) (sat.mono x xn j jn))

lemma uniform_mix (sat : RankHigh.Saturates n h A Y) (full : (n:ℝ)*h=1) (inn : i < n) :
    RankHigh.mass n h (mix h ρ Y) i = h := by
  have a := sat.uniform i inn
  have b := RankHigh.total h n
  rw [RankHigh.point,full,one_pow] at b
  unfold RankHigh.mass
  simp only [diff_mix,mul_add,sum_add_distrib,← Finset.sum_mul,b,one_mul]
  have e : ∑ x ∈ range n, RankHigh.prob h x*((1-ρ)*RankHigh.delta Y x i) = (1-ρ)*RankHigh.mass n h Y i := by
    rw [RankHigh.mass,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e,a]
  ring

lemma cdf_average (sat : RankHigh.Saturates n h A Y) (full : (n:ℝ)*h=1) (il : i ≤ n) :
    ∑ x ∈ range n, RankHigh.prob h x*mix h ρ Y x i = RankHigh.point h i := by
  induction il using Nat.decreasingInduction with
  | self =>
    have t := RankHigh.total h n
    rw [RankHigh.point,full,one_pow] at t
    rw [RankHigh.point,full,← t]
    exact sum_congr rfl fun x hx => by rw [full_mix sat full x (mem_range.mp hx),mul_one]
  | of_succ i hi ih =>
    have e := uniform_mix (ρ:=ρ) sat full (i:=i) hi
    simp only [RankHigh.mass,RankHigh.delta,mul_sub,sum_sub_distrib,ih,RankHigh.point_step] at e
    linarith only [e]

lemma actual_density (hh : 0<h) (inn : i<n) {s g : ℝ} (sh : shape i h A s g) :
    density n h A i = RankHigh.den (RankHigh.point h i) h s g + extra n i h A (fun _ => 1) := by
  have e : (∑ x ∈ range i, RankHigh.prob h x*RankHigh.delta A x i) = RankHigh.point h i^2*(h*s) := by
    rw [← RankHigh.total,Finset.sum_mul]
    exact sum_congr rfl fun x hx => by rw [sh.1 _ (mem_range.mp hx)]
  have v : (∑ x ∈ Ico (i+1) n, RankHigh.prob h x*RankHigh.delta A x i) =
      extra n i h A (fun _ => 1)*h := by
    rw [extra,weightedTail,Finset.sum_mul]
    refine sum_congr rfl fun x _ => ?_
    field_simp
  unfold density RankHigh.mass
  rw [← sum_range_add_sum_Ico _ (show i+1 ≤ n from inn),sum_range_succ,e,v,sh.2,
    RankHigh.prob,RankHigh.point_step,div_eq_iff hh.ne']
  unfold RankHigh.den
  ring

lemma copy (hh : 0<h) (inn : i<n) (sat : RankHigh.Saturates n h A Y) (high : 1 ≤ density n h A i)
    (x : ℕ) (xn : x<n) :
    RankHigh.delta (mix h ρ Y) x i = ρ*h+(1-ρ)*RankHigh.delta A x i/density n h A i := by
  have he : h ≤ RankHigh.mass n h A i := by
    simpa using (le_div_iff₀ hh).mp high
  have e := RankHigh.exact_copy hh sat inn he x xn
  have p : 0 < density n h A i := lt_of_lt_of_le zero_lt_one high
  rw [diff_mix,add_right_inj,eq_div_iff p.ne',density]
  field_simp
  <;> linarith only [congrArg (fun z : ℝ => (1-ρ)*z) e]

lemma new_shape (hh : 0<h) (inn : i<n) (sat : RankHigh.Saturates n h A Y) (high : 1 ≤ density n h A i)
    (s g : ℝ) (sh : shape i h A s g) :
    shape i h (mix h ρ Y) (ρ+(1-ρ)*s/density n h A i) (ρ*h+(1-ρ)*g/density n h A i) := by
  constructor
  · intro x hx
    rw [copy hh inn sat high x (by omega),sh.1 x hx]
    ring
  rw [copy hh inn sat high i inn,sh.2]

lemma amplify (hh : 0<h) {s g a : ℝ} (sh : shape i h Y s g)
    (same : ∀ x ≤ i, Y x (i+1)=a) :
    shape i h (RankHigh.power Y) (s*RankHigh.cub a (a-h*s)) (g*RankHigh.cub a (a-g)) := by
  constructor
  · intro x hx
    have u := sh.1 x hx
    unfold RankHigh.delta at u
    have e := same x hx.le
    unfold RankHigh.delta RankHigh.power
    rw [pow_cub,u,e,show Y x i=a-h*s by linarith only [u,e]]
    ring
  have u := sh.2
  unfold RankHigh.delta at u
  have e := same i le_rfl
  unfold RankHigh.delta RankHigh.power
  rw [pow_cub,u,e,show Y i i=a-g by linarith only [u,e]]

end
end RankCooling

open RankHigh Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
namespace RankCooling
noncomputable section
variable {n i : ℕ} {h ρ : ℝ} {A Y : RankHigh.Profile}

lemma chord (a b : ℝ) (ha : 0 ≤ a) (ab : a ≤ b) :
    4*a^3*(b-a) ≤ b^4-a^4 ∧ b^4-a^4 ≤ 4*b^3*(b-a) := by
  have hb := ha.trans ab
  constructor
  · linarith only [show 0 ≤ (b-a)^2*(b^2+2*a*b+3*a^2) by positivity]
  linarith only [show 0 ≤ (b-a)^2*(3*b^2+2*a*b+a^2) by positivity]

lemma lower (hh : 0<h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (sat : RankHigh.Saturates n h A Y) (inn : i < n) (x : ℕ) (xn : x<n) :
    ρ*(108/25*mix h ρ Y x i-216/125) ≤ RankHigh.delta (RankHigh.power (mix h ρ Y)) x i/h := by
  let a := mix h ρ Y x i
  let b := mix h ρ Y x (i+1)
  have a0 : 0 ≤ a := pos_mix hh hp hr sat x i xn inn.le
  have ab : a ≤ b := monotone_mix hh hp hr sat x xn _ _ (Nat.le_succ _) inn
  have diff : ρ*h ≤ b-a := by
    change ρ*h ≤ RankHigh.delta (mix h ρ Y) x i
    rw [diff_mix]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr) (sat.mono _ xn _ inn))
  have t : 108/25*a-216/125 ≤ 4*a^3 := by
    linarith only [show 0 ≤ (a-3/5)^2*(a+6/5) by positivity]
  change ρ*(108/25*a-216/125) ≤ (b^4-a^4)/h
  apply (le_div_iff₀ hh).mpr
  linarith only [(chord _ _ a0 ab).1,
    mul_le_mul_of_nonneg_left diff (by positivity : 0 ≤ 4*a^3),
    mul_le_mul_of_nonneg_left t (mul_nonneg hp hh.le)]

lemma low_total (hh : 0<h) (full : (n:ℝ)*h=1) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (sat : RankHigh.Saturates n h A Y) (inn : i < n) {c : ℝ}
    (cap : ∀ x ≤ i, mix h ρ Y x (i+1) ≤ c) :
    ρ*(108/25*(RankHigh.point h i-RankHigh.point h (i+1)^2*c)-216/125*(1-RankHigh.point h (i+1)^2)) ≤
      extra n i h (RankHigh.power (mix h ρ Y)) (fun _ => 1) := by
  have a : (∑ x ∈ range (i+1), RankHigh.prob h x*mix h ρ Y x i) ≤ RankHigh.point h (i+1)^2*c := by
    rw [← RankHigh.total,Finset.sum_mul]
    refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (RankHigh.prob_pos hh x).le
    have xl := Nat.le_of_lt_succ (mem_range.mp hx)
    exact (monotone_mix hh hp hr sat x (xl.trans_lt inn) _ _ (Nat.le_succ i) inn).trans (cap x xl)
  have e := cdf_average (ρ:=ρ) sat full inn.le
  have w := RankHigh.total h n
  have q : RankHigh.point h n=1 := full
  rw [q,one_pow,← sum_range_add_sum_Ico _ (show i+1 ≤ n from inn),RankHigh.total] at w
  rw [← sum_range_add_sum_Ico _ (show i+1 ≤ n from inn)] at e
  have sub : RankHigh.point h i-RankHigh.point h (i+1)^2*c ≤
      ∑ x ∈ Ico (i+1) n, RankHigh.prob h x*mix h ρ Y x i := by linarith only [e,a]
  unfold extra weightedTail
  refine le_trans (b:=∑ x ∈ Ico (i+1) n, RankHigh.prob h x*(ρ*(108/25*mix h ρ Y x i-216/125))) ?_ ?_
  · have eq : ∑ x ∈ Ico (i+1) n, RankHigh.prob h x*(ρ*(108/25*mix h ρ Y x i-216/125)) =
        ρ*(108/25*(∑ x ∈ Ico (i+1) n, RankHigh.prob h x*mix h ρ Y x i)-
          216/125*(∑ x ∈ Ico (i+1) n, RankHigh.prob h x)) := by
      simp only [mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by ring
    linarith only [eq,mul_le_mul_of_nonneg_left sub hp,congrArg (fun z : ℝ => ρ*z) w]
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (by simp only [one_mul];exact lower hh hp hr sat inn x (mem_Ico.mp hx).2) (RankHigh.prob_pos hh x).le

lemma high_total (hh : 0<h) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (sat : RankHigh.Saturates n h A Y) (inn : i < n) (high : 1 ≤ density n h A i)
    (f : ℕ → ℝ) (pos : ∀ x < n, 0 ≤ f x) :
    extra n i h (RankHigh.power (mix h ρ Y)) f ≤
      ρ*weightedTail n i h (slope h ρ Y f) +
        (1-ρ)/density n h A i*extra n i h A (slope h ρ Y f) := by
  unfold extra weightedTail
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨xi,xn⟩ := mem_Ico.mp hx
  let a := mix h ρ Y x i
  let b := mix h ρ Y x (i+1)
  let c := mix h ρ Y x x
  have a0 : 0 ≤ a := pos_mix hh hp hr sat _ _ xn inn.le
  have ab : a ≤ b := monotone_mix hh hp hr sat x xn _ _ (Nat.le_succ _) inn
  have bc : b ≤ c := monotone_mix hh hp hr sat x xn _ _ xi xn.le
  have z : RankHigh.delta (RankHigh.power (mix h ρ Y)) x i/h ≤
      4*c^3*(ρ+(1-ρ)/density n h A i*(RankHigh.delta A x i/h)) := by
    have u := (chord a b a0 ab).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a0.trans ab) bc 3) (by norm_num : (0:ℝ) ≤ 4)) (sub_nonneg.mpr ab))
    change b^4-a^4 ≤ 4*c^3*RankHigh.delta (mix h ρ Y) x i at u
    rw [copy hh inn sat high x xn] at u
    apply (div_le_iff₀ hh).mpr
    refine le_trans u (le_of_eq ?_)
    have l : 0 < density n h A i := lt_of_lt_of_le zero_lt_one high
    field_simp
    <;> ring
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left z (pos _ xn))
    (RankHigh.prob_pos hh x).le) (le_of_eq ?_)
  unfold slope c
  ring
end
end RankCooling

open RankCooling

theorem condorcet_rank_redraw_excess (n i : ℕ) (h ρ : ℝ)
    (hh : 0 < h) (full : (n:ℝ)*h=1) (hp : 0 ≤ ρ) (hr : ρ ≤ 1)
    (A Y : RankHigh.Profile) (sat : RankHigh.Saturates n h A Y) (inn : i < n)
    (high : 1 ≤ RankCooling.density n h A i)
    (c : ℝ) (cap : ∀ x ≤ i, RankCooling.mix h ρ Y x (i+1) ≤ c) :
    let Z := RankCooling.mix h ρ Y
    ρ*(108/25*(RankHigh.point h i-RankHigh.point h (i+1)^2*c)-
      216/125*(1-RankHigh.point h (i+1)^2)) ≤
      RankCooling.extra n i h (RankHigh.power Z) (fun _ => 1) ∧
    ∀ f : ℕ → ℝ, (∀ x < n, 0 ≤ f x) →
      RankCooling.extra n i h (RankHigh.power Z) f ≤
        ρ*RankCooling.weightedTail n i h (RankCooling.slope h ρ Y f)+
        (1-ρ)/RankCooling.density n h A i*
          RankCooling.extra n i h A (RankCooling.slope h ρ Y f) := by
  exact ⟨low_total hh full hp hr sat inn cap,high_total hh hp hr sat inn high⟩
