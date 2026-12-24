import AFTD.Prelude
import AFTD.Kb.Tcs.Op4040ThirdSignLargeOrder
import AFTD.Kb.Tcs.Op4040OptimizerFirstLower
import AFTD.Kb.Tcs.Op4040ZonalContact
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.Op4040FirstTwoSigns
import AFTD.Kb.Tcs.Op4040ZonalVariation
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.Op4040OptimizerStrictCubic

/-!
# op4040_cubic_resolvent_threshold

Topic: combinatorics   Node: 2b9b8adbb34b

Provenance: original. Related work: OP-4040, IN-2586. Ordinary linear program of arXiv:2612.00830, motivated by the unequal-radius question of arXiv:2612.17520. Refines the angular resolvent method of op4040_third_sign_large_order and the discrete interpolation of op4040_optimizer_strict_cubic. The latter applies at every cutoff when 10p≥29d, at cutoffs m≥6p when p≥2d, and at cutoffs m≥72p when 4p≥7d. The scalar obstruction is for the method. Its necessity is not claimed for the cubic sign of optimizers.

For natural numbers d at least three and p at least four, the following two claims hold. First, there are reals t,x,y,z with z at most y at most x, the sum of x and d/(4(d−1)) strictly less than t, t plus (p+d−2)y equal to (p−1)/(2p+d−4), and t plus (p+d−1)z at least p/(2p+d−2), if and only if d(5d−8) is strictly less than 4p(p−d−1). Second, under this strict numerical inequality, for every sufficiently large natural cutoff m, every dimension d zonal series through degree m maximizing its value at one among those nonnegative on the closed interval from minus one to one with constant coefficient one and nonpositive coefficients above p has strictly positive coefficient of degree three.
-/

open Filter Finset ZonalShift
namespace ZonalCubicThreshold
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
open CubicFlux

def P (D k : ℝ) := 2*k+D-2
def B (D t k : ℝ) := k-1-t*P D k
def width (D p : ℝ) := 4*p^2 - 4*(D+3)*p - 5*D^2 - 12*D - 4
def floorRate (D : ℝ) := (D+2)/(4*(D+1))
def price (D p : ℝ) := D/(P D p*(P D p+2))
def level (D p : ℝ) := (p-1)/P D p
def slope (D p : ℝ) := level D p-(p+D)*price D p

lemma gap {D p : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p) :
    slope D p-floorRate D-price D p =
      D*width D p/(4*(D+1)*P D p*(P D p+2)) := by
  have Pp : 0 < P D p := by unfold P; linarith
  have h : 0 < D+1 := by linarith
  unfold slope level floorRate price
  field_simp
  unfold width P
  ring

lemma necessary {D p t x y z : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p) (hy : y ≤ x)
    (hz : z ≤ y) (low : floorRate D+x < t)
    (atp : t+(p+D)*y=level D p)
    (next : p/(P D p+2) ≤ t+(p+D+1)*z) :
    0 < width D p := by
  have h : 0 < P D p := by unfold P;linarith
  have pd : 0 < p+D := by linarith
  have e : p/(P D p+2) = level D p + price D p := by
    unfold level price
    field_simp
    unfold P
    ring
  have w : price D p ≤ y := by
    linarith only [e,next,atp,mul_le_mul_of_nonneg_left hz (show 0 ≤ p+D+1 by linarith)]
  have g : 0 < slope D p-floorRate D-price D p := by
    unfold slope
    linarith only [w,low,hy,atp,mul_le_mul_of_nonneg_left w pd.le]
  rw [gap hd hp] at g
  have a : 0 < 4*(D+1)*P D p*(P D p+2) := by positivity
  exact pos_of_mul_pos_right ((div_pos_iff_of_pos_right a).mp g) (by linarith)

lemma choice {D p : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p) (en : 0 < width D p) :
    ∃ t b : ℝ, price D p < b ∧ floorRate D+b < t ∧ t+(p+D)*b=level D p := by
  have Pp : 0 < P D p := by unfold P;linarith
  have h : 0 < slope D p-floorRate D-price D p := by
    rw [gap hd hp]; positivity
  let u := p+D+1
  let e := (slope D p-floorRate D-price D p)/(2*u)
  have up : 0 < u := by unfold u;linarith
  have ep : 0 < e := by unfold e;positivity
  have eq : e*(2*u) = slope D p-floorRate D-price D p := by
    unfold e; field_simp
  refine ⟨slope D p-(p+D)*e,price D p+e,by linarith,?_,?_⟩
  · unfold u at eq; linarith only [eq,h]
  unfold slope
  ring

lemma setup {D p : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p) (en : 0 < width D p) :
    ∃ t W G : ℝ, 0 < t ∧ t < 1/2 ∧ 0 < W ∧
      1 < (t-floorRate D)*W ∧ (p+D)*P D p = B D t p*W ∧
      0 < B D t p ∧ 0 < G ∧ G=4*p+3*D-W*(1-2*t) := by
  obtain ⟨t,b,bq,hb,atp⟩ := choice hd hp en
  have H : 0 < P D p := by unfold P;linarith
  have b0 : 0 < b := lt_trans (by unfold price;positivity) bq
  have d0 : 0 < floorRate D := by unfold floorRate;positivity
  have tl : 0 < t := by linarith
  have small : level D p < 1/2 := by
    unfold level
    rw [div_lt_iff₀ H]
    unfold P;linarith
  have tp : t < 1/2 := by linarith only [small,atp,mul_pos (show 0 < p+D by linarith) b0]
  have z : B D t p = (p+D)*P D p*b := by
    unfold level at atp
    have x := (eq_div_iff H.ne').mp atp
    unfold B
    linarith only [x]
  have z0 : 0 < B D t p := by rw [z];positivity
  have eq : (p+D)*P D p = B D t p*(1/b) := by rw [z];field_simp
  refine ⟨t,1/b,4*p+3*D-(1/b)*(1-2*t),tl,tp,by positivity,?_,eq,z0,?_,rfl⟩
  · rw [← mul_div_assoc,mul_one,lt_div_iff₀ b0];linarith
  apply pos_of_mul_pos_right _ z0.le
  have y : D < b*(P D p*(P D p+2)) := (div_lt_iff₀ (by positivity)).mp bq
  have v := mul_lt_mul_of_pos_left y (show 0 < p+D by linarith)
  calc
    0 < (p+D)*(b*(P D p*(P D p+2))-D) := by linarith only [v]
    _ = B D t p*(4*p+3*D-1/b*(1-2*t)) := by
      rw [mul_sub (B D t p),←mul_assoc (B D t p) (1/b),←eq]
      rw [show (p+D)*(b*(P D p*(P D p+2))-D) = B D t p*(P D p+2)-D*(p+D)
        by rw [z];ring]
      unfold B P;ring

lemma chooseRate {D p t W G : ℝ} (hd : 1 ≤ D) (hp : 4 ≤ p) (tl : 0 < t)
    (tp : t < 1/2) (wp : 0 < W) (priceLt : 1 < (t-floorRate D)*W)
    (bp : 0 < B D t p) (gp : 0 < G) :
    ∀ᶠ m : ℕ in atTop, p+1 < (m:ℝ) ∧ ∃ c r : ℝ, 0 < c ∧ 0 < r ∧
      r = c*W-p*(p+D) ∧ (floorRate D + c/(r+D+1) < t) ∧
      c*(G+2*((m:ℝ)-p-1)) = B D t m*((m:ℝ)+p+D) ∧
      B D t (p+1)*(2*p+D+1) ≤ c*G := by
  have s : 0 < 1-2*t := by linarith
  have tp' : 0 < t-floorRate D := pos_of_mul_pos_left (by linarith only [priceLt]) wp.le
  have j : 0 < (t-floorRate D)*W-1 := by linarith
  let T := 1 + p*(p+D)/W + (t-floorRate D)*(p*(p+D))/((t-floorRate D)*W-1) +
      B D t (p+1)*(2*p+D+1)/G
  have b1 : 0 < B D t (p+1) := by unfold B P at *; linarith only [bp,s]
  have a : 0 < p*(p+D)/W := by positivity
  have b : 0 < (t-floorRate D)*(p*(p+D))/((t-floorRate D)*W-1) := by positivity
  have l : 0 < B D t (p+1)*(2*p+D+1)/G := by positivity
  have T0 : 0 < T := by unfold T;linarith
  have lim : Tendsto (fun m : ℕ => (m:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually (eventually_gt_atTop (p+1)),
    lim.eventually (eventually_ge_atTop G),
    lim.eventually (eventually_ge_atTop ((3*T+1+t*(D-2))/(1-2*t)))] with m hm hG large
  have endm : 0 < G+2*((m:ℝ)-p-1) := by linarith
  have big : 3*T ≤ B D t m := by
    have v := (div_le_iff₀ s).mp large
    unfold B P;linarith only [v]
  let c := B D t m*((m:ℝ)+p+D)/(G+2*((m:ℝ)-p-1))
  have ct : T ≤ c := by
    unfold c
    rw [le_div_iff₀ endm]
    have w : G+2*((m:ℝ)-p-1) ≤ 3*((m:ℝ)+p+D) := by linarith
    linarith only [mul_le_mul_of_nonneg_left w T0.le,
      mul_le_mul_of_nonneg_right big (show 0 ≤ (m:ℝ)+p+D by positivity)]
  have cp := T0.trans_le ct
  let r := c*W-p*(p+D)
  have rp : 0 < r := by
    unfold r
    rw [sub_pos,←div_lt_iff₀ wp]
    unfold T at ct;linarith only [a,b,l,ct]
  refine ⟨hm,c,r,cp,rp,rfl,?_,div_mul_cancel₀ _ endm.ne',?_⟩
  · have tcost : (t-floorRate D)*(p*(p+D)) < c*((t-floorRate D)*W-1) := by
      rw [←div_lt_iff₀ j]
      unfold T at ct;linarith only [a,b,l,ct]
    have pos : 0 < r+D+1 := by positivity
    rw [← lt_sub_iff_add_lt',div_lt_iff₀ pos]
    unfold r
    linarith only [tcost,mul_pos tp' (show 0 < D+1 by linarith)]
  rw [←div_le_iff₀ gp]
  unfold T at ct;linarith only [a,b,l,ct]

lemma good {D p t W G c r m : ℝ} (tp : t < 1/2)
    (origin : (p+D)*P D p = B D t p*W)
    (form : G=4*p+3*D-W*(1-2*t)) (hm : p+1 < m)
    (er : r=c*W-p*(p+D)) (em : c*(G+2*(m-p-1)) = B D t m*(m+p+D))
    (seed : B D t (p+1)*(2*p+D+1) ≤ c*G)
    (k : ℝ) (pk : p ≤ k) (km : k ≤ m) (step : k=p ∨ p+1 ≤ k) :
    let V := c*(k+D)*P D k-B D t k*(r+k*(k+D))
    0 ≤ V ∧ (k=p ∨ k=m → V=0) := by
  let U (v : ℝ) := c*(G+2*(v-p-1)) - B D t v*(v+p+D)
  have h : U m = 0 := sub_eq_zero.mpr em
  have h1 : 0 ≤ U (p+1) := by
    dsimp only [U];linarith only [seed]
  have eq : c*(k+D)*P D k-B D t k*(r+k*(k+D))=(k-p)*U k := by
    unfold U
    rw [er,form]
    unfold B P at origin ⊢
    linear_combination c*origin
  dsimp only
  rw [eq]
  constructor
  · rcases step with rfl|le
    · simp
    apply mul_nonneg (sub_nonneg.mpr pk)
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hm)
    calc
      0 ≤ (m-k)*U (p+1) + (k-(p+1))*U m +
          (1-2*t)*(m-k)*(k-(p+1))*(m-(p+1)) :=
        add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr km) h1)
          (by rw [h,mul_zero])) (mul_nonneg (mul_nonneg (mul_nonneg
          (by linarith) (sub_nonneg.mpr km)) (sub_nonneg.mpr le)) (sub_nonneg.mpr hm.le))
      _ = (m-(p+1))*U k := by unfold U B P;ring
  rintro (e|e)
  · rw [e,sub_self,zero_mul]
  rw [e,h,mul_zero]

def rise (t c r : ℝ) (d k : ℕ) :=
  t*(k:ℝ)+Q c r d k-dropRate d k
def desc (t c r : ℝ) (d k : ℕ) :=
  dropRate d k*up d (k-2)+(1/4-t)*(k:ℝ)+rise t c r d k*(1-up d k)

lemma rates (d p : ℕ) (hd : 3 ≤ d) (hp : 4 ≤ p) (gap0 : 0 < width ((d:ℝ)-2) p) :
    ∀ᶠ m : ℕ in atTop, p ≤ m ∧
    ∃ t c r : ℝ, 0 < c ∧ 0 < r ∧ desc t c r d 1 < 0 ∧
      ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ rise t c r d k ∧
         (k=p ∨ k=m → rise t c r d k=0) ∧ 0 ≤ desc t c r d k := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  let D := (d:ℝ)-2
  have d0 : 1 ≤ D := by unfold D;linarith
  obtain ⟨t,W,G,tl,tp,wp,j,o,b0,gp,g⟩ := setup d0 hp' gap0
  filter_upwards [chooseRate d0 hp' tl tp wp j b0 gp,eventually_ge_atTop p] with m all hm
  obtain ⟨hm',c,r,hc,hr,er,cost,em,start⟩ := all
  refine ⟨hm,t,c,r,hc,hr,?_,?_⟩
  · unfold floorRate D at cost
    simp only [desc,rise,Q,dropRate,up,Nat.cast_one,if_neg (by decide : ¬2 ≤ 1),
      if_neg (by decide : (1:ℕ) ≠ 0),zero_mul,mul_one,one_mul]
    rw [show 2+(d:ℝ)-2=d by ring,show 1+(d:ℝ)-2=(d:ℝ)-2+1 by ring]
    have z : 0 < (d:ℝ) := by linarith
    have h : 0 < (d:ℝ)-2+1 := by linarith
    have b : 0 < r+((d:ℝ)-2)+1 := by linarith
    rw [← add_assoc r]
    field_simp at cost ⊢
    linarith only [cost]
  intro k pk km
  have pk' : (p:ℝ) ≤ k := by exact_mod_cast pk
  have km' : (k:ℝ) ≤ m := by exact_mod_cast km
  have a : 0 < 2*(k:ℝ)+d-4 := by linarith
  have u : 0 < (k:ℝ) := by linarith
  have v : 0 < r+(k:ℝ)*(k+d-2) := add_pos hr (mul_pos u (by linarith))
  have step : (k:ℝ) = p ∨ (p:ℝ)+1 ≤ k := by
    exact_mod_cast (show k = p ∨ p+1 ≤ k by omega)
  have J := good tp o g hm' er em start k pk' km' step
  have eq : rise t c r d k =
      (k:ℝ)*(c*(k+D)*P D k-B D t k*(r+k*(k+D)))/((2*k+d-4)*(r+(k:ℝ)*(k+d-2))) := by
    unfold rise Q B P D
    rw [dropRate,if_pos (by omega)]
    rw [eq_div_iff (mul_pos a v).ne',sub_mul,add_mul,
      mul_comm (2*(k:ℝ)+d-4) (r+(k:ℝ)*(k+d-2))]
    have eq1 (x y z : ℝ) (h : y ≠ 0) : x / y * (y*z) = x*z := by
      rw [←mul_assoc,div_mul_cancel₀ _ h]
    have eq2 (x y z : ℝ) (h : y ≠ 0) : x / y * (z*y) = x*z := by
      rw [mul_comm z y,eq1 x y z h]
    rw [eq1 _ _ _ v.ne',eq2 _ _ _ a.ne']
    ring
  have l : 0 ≤ rise t c r d k := by
    rw [eq]
    exact div_nonneg (mul_nonneg u.le J.1) (mul_pos a v).le
  refine ⟨l,fun e => ?_,?_⟩
  · rw [eq,J.2 (by exact_mod_cast e),mul_zero,zero_div]
  have b : t*k ≤ dropRate d k := by
    have inc : 0 ≤ (1-2*t)*((k:ℝ)-p) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr pk')
    have e : t*(2*(k:ℝ)+d-4) ≤ k-1 := by
      unfold B P D at b0
      linarith only [b0,inc]
    rw [dropRate,if_pos (by omega),le_div_iff₀ a]
    linarith only [mul_le_mul_of_nonneg_left e u.le]
  have um : 1/2 ≤ up d (k-2) := by
    rw [up,if_neg (by omega),Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    rw [le_div_iff₀ (by linarith)]
    linarith
  have w := mul_nonneg l (sub_nonneg.mpr (ups d k (by omega)).2)
  unfold desc
  linarith only [w,mul_le_mul b um (by norm_num) ((mul_pos tl u).le.trans b),
    mul_lt_mul_of_pos_right tp u]

def action (d : ℕ) (t c r : ℝ) (k : ℕ) (z : ℝ) :=
  (1:ℝ)*z*(dropRate d k*(spherical_zonal_term d (k-2) z-spherical_zonal_term d k z)) +
    (1:ℝ)/4*((k:ℝ)*spherical_zonal_term d (k-1) z-k*spherical_zonal_term d k z) -
    t*((k:ℝ)*spherical_zonal_term d (k-1) z-z*(k*spherical_zonal_term d k z)) -
    (1-z)*(Q c r d k*spherical_zonal_term d k z)

lemma atContact (d m : ℕ) (hd : 2 ≤ d) (f : ℕ → ℝ)
    (hF : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (t c r : ℝ) (hc : 0 < c) (hr : 0 < r) (z : ℝ) (hz : |z| ≤ 1)
    (he : z=1 ∨ spherical_zonal_series d m f z = 0) :
    0 ≤ ∑ k ∈ range (m+1), f k*action d t c r k z := by
  rcases he with rfl|he
  · apply sum_nonneg
    intro k _
    simp only [action,(spherical_zonal_term_one d _ hd).1,sub_self,one_mul,mul_zero,zero_mul]
    simp
  have a := op4040_zonal_contact d m hd f hF z hz he
  have b := contact d m hd f hF c r hc hr z hz he
  have v := vanish d m hd f hF z hz he
  let D := ∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z
  let J := ∑ k ∈ range (m+1), f k*Q c r d k*spherical_zonal_term d k z
  have h : 0 ≤ -(1-z)*((1:ℝ)*(z+1/2)^2*D+J) :=
    mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (sub_nonneg.mpr (abs_le.mp hz).2))
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) a) b)
  apply h.trans
  apply le_of_eq
  calc
    _ = -(1-z)*((1:ℝ)*(z+1/2)^2*D+J) +
        ((1:ℝ)*z^2+(1:ℝ)/4-t)*((∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d (k-1) z)-z*D) := by
          rw [v,show (∑ k ∈ range (m+1), f k*(k:ℝ)*spherical_zonal_term d k z)=D from rfl]
          ring
    _ = _ := by
      simp only [D,J,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [action,jump d k hd]
      ring

lemma modes (d : ℕ) (hd : 2 ≤ d) (t c r : ℝ) (k : ℕ) (z : ℝ) :
    action d t c r k z =
      ((1:ℝ)*dropRate d k*(1-up d (k-2)))*spherical_zonal_term d (k-3) z +
      desc t c r d k*spherical_zonal_term d (k-1) z +
      (rise t c r d k*up d k)*spherical_zonal_term d (k+1) z -
      ((1:ℝ)/4*(k:ℝ)+Q c r d k)*spherical_zonal_term d k z := by
  rcases lt_or_ge k 2 with h|h
  · have e : dropRate d k=0 := if_neg (not_le.mpr h)
    unfold action desc rise
    rw [e]
    linear_combination (t*(k:ℝ)+Q c r d k) * mulZ d k hd z
  have v := mulZ d (k-2) hd z
  rw [show k-2+1=k-1 by omega,show k-2-1=k-3 by omega] at v
  unfold action desc rise
  linear_combination (1:ℝ)*dropRate d k * v + (t*(k:ℝ)+Q c r d k-(1:ℝ)*dropRate d k) * mulZ d k hd z

lemma totalNeg (d p m : ℕ) (hd : 3 ≤ d) (hp : 4 ≤ p) (hm : p ≤ m)
    (f U : ℕ → ℝ) (hl : 0 < f 1)
    (ht : ∀ k : ℕ, p < k → k ≤ m → f k ≤ 0)
    (u0 : U 0=1) (hu : ∀ k : ℕ, 1 ≤ k → k ≤ m →
        0 ≤ U k ∧ (k ≤ p ∨ f k ≠ 0 → U k=0))
    (t c r : ℝ) (low : desc t c r d 1 < 0)
    (good : ∀ k : ℕ, p ≤ k → k ≤ m → 0 ≤ rise t c r d k ∧
       (k=p ∨ k=m → rise t c r d k=0) ∧ 0 ≤ desc t c r d k)
    (neg : f 3 ≤ 0) :
    (∑ k ∈ range (m+1), f k * (((1:ℝ)*dropRate d k*(1-up d (k-2)))*U (k-3) +
      desc t c r d k*U (k-1) + (rise t c r d k*up d k)*U (k+1) -
      ((1:ℝ)/4*(k:ℝ)+Q c r d k)*U k)) < 0 := by
  have hd2 : 2 ≤ d := by omega
  have base (k : ℕ) (h : 1 ≤ k) (u : k ≤ p) : U k = 0 :=
    (hu k h (u.trans hm)).2 (Or.inl u)
  have uni : 0 < 1-up d 1 := by
    rw [up,if_neg (by decide : (1:ℕ) ≠ 0),Nat.cast_one,sub_pos]
    have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
    rw [div_lt_one (by linarith)]
    linarith
  have pos : 0 < dropRate d 3 := by
    rw [dropRate,if_pos (by decide)]
    push_cast
    have dr : (3:ℝ) ≤ d := by exact_mod_cast hd
    exact div_pos (by norm_num) (by linarith)
  apply sum_neg'
  · intro k hk
    have km : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
    rcases lt_or_ge k p with kp|pk
    · rw [base (k+1) (by omega) (by omega),mul_zero,add_zero]
      by_cases k0 : k=0
      · simp [k0,dropRate,desc,rise,Q]
      rw [base k (by omega) (by omega),mul_zero,sub_zero]
      by_cases k1 : k=1
      · subst k
        simpa [dropRate,u0] using mul_nonpos_of_nonneg_of_nonpos hl.le low.le
      rw [base (k-1) (by omega) (by omega),mul_zero,add_zero]
      by_cases k2 : k=2
      · subst k
        simp [up]
      by_cases k3 : k=3
      · subst k
        simpa only [show (3:ℕ)-3=0 by rfl,show (3:ℕ)-2=1 by rfl,u0,mul_one] using
          mul_nonpos_of_nonpos_of_nonneg neg (mul_nonneg (mul_nonneg (by norm_num) pos.le) uni.le)
      rw [base (k-3) (by omega) (by omega),mul_zero,mul_zero]
    obtain ⟨a,b,g⟩ := good k pk km
    by_cases fk : f k=0
    · simp [fk]
    rw [(hu k (by omega) km).2 (.inr fk),mul_zero,sub_zero]
    rcases eq_or_lt_of_le pk with e|e
    · subst k
      simp only [b (.inl rfl),base (p-3) (by omega) (by omega),base (p-1) (by omega) (by omega),
        mul_zero,zero_mul,add_zero,le_refl]
    apply mul_nonpos_of_nonpos_of_nonneg (ht k e km)
    refine add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (signRate d k hd2)) (sub_nonneg.mpr (ups d (k-2) hd2).2)) (hu _ (by omega) (by omega)).1)
      (mul_nonneg g (hu _ (by omega) (by omega)).1)) ?_
    rcases eq_or_lt_of_le km with km|km
    · rw [b (.inr km),zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg a (ups d k hd2).1.le) (hu _ (by omega) (by omega)).1
  refine ⟨1,mem_range.mpr (by omega),?_⟩
  rw [base (1+1) (by decide) (by omega),base 1 (by decide) (by omega)]
  simpa [dropRate,u0] using mul_neg_of_pos_of_neg hl low
end
end ZonalCubicThreshold
open ZonalCubicThreshold in

theorem op4040_cubic_resolvent_threshold (d p : ℕ) (hd : 3 ≤ d) (hp : 4 ≤ p) :
    ((∃ t x y z : ℝ, z ≤ y ∧ y ≤ x ∧ (d:ℝ)/(4*(d-1))+x < t ∧
        t+(p+(d:ℝ)-2)*y = ((p:ℝ)-1)/(2*p+d-4) ∧
        (p:ℝ)/(2*p+d-2) ≤ t+(p+(d:ℝ)-1)*z) ↔
      (d:ℝ)*(5*d-8) < 4*p*((p:ℝ)-d-1)) ∧
    ((d:ℝ)*(5*d-8) < 4*p*((p:ℝ)-d-1) →
      ∀ᶠ m : ℕ in Filter.atTop, ∀ f : ℕ → ℝ, f 0 = 1 →
        (∀ k : ℕ, p < k → k ≤ m → f k ≤ 0) →
        (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z) →
        (∀ g : ℕ → ℝ, g 0 = 1 → (∀ k : ℕ, p < k → k ≤ m → g k ≤ 0) →
          (∀ z : ℝ, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m g z) →
          spherical_zonal_series d m g 1 ≤ spherical_zonal_series d m f 1) →
        0 < f 3) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hp' : (4:ℝ) ≤ p := by exact_mod_cast hp
  let D := (d:ℝ)-2
  have h : 1 ≤ D := by unfold D;linarith
  have eq : (d:ℝ)*(5*d-8) < 4*p*((p:ℝ)-d-1) ↔ 0 < width D p := by
    unfold width D
    constructor <;> intro a <;> linarith
  have e1 : (d:ℝ)/(4*(d-1)) = floorRate D := by unfold floorRate D;ring
  have e2 : ((p:ℝ)-1)/(2*p+d-4) = level D p := by unfold level P D;ring
  have e3 : (p:ℝ)/(2*p+d-2) = (p:ℝ)/(P D p+2) := by unfold P D;ring
  have e4 : (p:ℝ)+d-2 = p+D := by unfold D;ring
  have e5 : (p:ℝ)+d-1 = p+D+1 := by unfold D;ring
  constructor
  · simp only [e1,e2,e3,e4,e5,eq]
    constructor
    · rintro ⟨t,x,y,z,zy,yx,l,v,a⟩
      exact necessary h hp' yx zy l v a
    intro sign
    have H : 0 < P D p := by unfold P;linarith
    have s : 0 < slope D p-floorRate D-price D p := by rw [gap h hp'];positivity
    refine ⟨slope D p,price D p,price D p,price D p,le_rfl,le_rfl,by linarith,?_,?_⟩
    · unfold ZonalCubicThreshold.slope;ring
    have x : (p:ℝ)/(P D p+2)=level D p+price D p := by
      unfold level price;field_simp;unfold P;ring
    rw [x]
    unfold ZonalCubicThreshold.slope
    exact le_of_eq (by ring)
  intro ok
  filter_upwards [rates d p hd hp (eq.mp ok)] with m hrate
  obtain ⟨hm,t,c,r,hc,hr,low,good⟩ := hrate
  intro f hf ht hF best
  classical
  by_contra! neg
  have hd2 : 2 ≤ d := by omega
  have fpos := op4040_optimizer_first_lower d p m hd2 (by omega) hm f hf ht hF best
  have dp : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have u : 0 < (d:ℝ)-1 := by linarith
  have hl : 0 < f 1 := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) fpos) (by positivity)
  obtain ⟨ι,s,w,z,hw,hw1,hu,_⟩ := op4040_contact_quadrature d p m hd2 f hf ht hF best
  let U (k : ℕ) := ∑ i ∈ s, w i*spherical_zonal_term d k (z i)
  have u0 : U 0=1 := by simp [U,(spherical_zonal_term_one d 0 hd2).2,hw1]
  have bad := totalNeg d p m hd hp hm f U hl ht u0 hu t c r low good neg
  apply bad.not_ge
  have v : 0 ≤ ∑ i ∈ s, w i*(∑ k ∈ range (m+1), f k*action d t c r k (z i)) := by
    refine sum_nonneg fun i hi => mul_nonneg (hw i hi).1 ?_
    exact atContact d m hd2 f hF t c r hc hr _ (hw i hi).2.1 (hw i hi).2.2
  apply v.trans
  apply le_of_eq
  simp only [U,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [modes d hd2]
  ring
