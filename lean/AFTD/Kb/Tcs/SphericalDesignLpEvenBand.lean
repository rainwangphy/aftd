import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalSeries
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.SphericalZonalSeriesEqSumTerm
import AFTD.Kb.Tcs.SphericalZonalTermOne
import AFTD.Kb.Tcs.Op4040OddOrderLift
import AFTD.Kb.Tcs.SphericalDesignLpValues
import AFTD.Kb.Tcs.Op4040OptimizerLowBand
import AFTD.Kb.Tcs.Op4040ZonalLowering
import AFTD.Kb.Tcs.SphericalDesignLpContactIff
import AFTD.Kb.Tcs.SphericalDesignLpBounded
import AFTD.Kb.Tcs.Op4040FixedCutoffOptimum
import AFTD.Kb.Tcs.Op4040ContactQuadrature
import AFTD.Kb.Tcs.SphericalDesignLpUpperCoefficients
import AFTD.Kb.Tcs.SphericalDesignLpSecondLower
import AFTD.Kb.Tcs.SphericalDesignLpFourthSign
import AFTD.Kb.Tcs.SphericalDesignLpUpperStrip
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas

/-!
# spherical_design_lp_even_band

Topic: combinatorics   Node: 7d2f67aea53f

Provenance: original. Related work: OP-4040, IN-2720. Ordinary spherical design LP as in arXiv:2612.00830 in the approach to the unequal-radius problem extending arXiv:2612.17520. Compare the classical nonnegative linearization criterion in https://math.uni.wroc.pl/~szwarc/ps/linear.pdf#page=2 and the low band in op4040_optimizer_low_band.

For natural numbers d, p, m with d ≥ 4, p ≥ 4, m ≥ p, let f be a sequence of real coefficients with f(0)=1, and f(k)≤0 whenever p<k≤m. Its normalized zonal series F through m in dimension d is nonnegative on [−1,1]. Assume F(1) is the greatest element (IsGreatest, including membership) of spherical_design_lp_values d p over all finite cutoffs. Let k be an even natural number, 4≤k≤p. Write A_i=ZonalShift.up d i and R=4 A_{k−2}(1−A_{k−1}). If (dR−1)(p+d−1)(p+d+2) ≤ (d−1)(p−1)(p+2), then f(k)≥0.
-/

open Set Filter Topology

namespace EvenZonalTangent

set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

/-- A normalized solution of the zonal equation in the squared coordinate.
For degree 2j the eigenvalue L is j(2j+d−2)/2. -/
structure Equation (d L : ℝ) (Y U V W : ℝ → ℝ) : Prop where
  dy : ∀ x, HasDerivAt Y (U x) x
  du : ∀ x, HasDerivAt U (V x) x
  dv : ∀ x, HasDerivAt V (W x) x
  one : Y 1 = 1
  ode : ∀ x ∈ Icc (0 : ℝ) 1,
    x * (1-x) * V x + (1-d*x)/2 * U x + L * Y x = 0

variable {d L r : ℝ} {Y U V W : ℝ → ℝ}

private lemma from_right {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b)
    (df : HasDerivAt f c a) (h : ∀ x ∈ Ioc a b, f a ≤ f x) : 0 ≤ c := by
  apply ge_of_tendsto df.tendsto_slope_zero_right
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr ht.1.le)
    (sub_nonneg.mpr (h (a+t) ⟨by linarith [ht.1], by linarith [ht.2]⟩))

private lemma last_zero {f : ℝ → ℝ} {a b : ℝ} (hf : Continuous f)
    (hab : a ≤ b) (ha : f a ≤ 0) (hb : 0 < f b) :
    ∃ x ∈ Ico a b, f x = 0 ∧ ∀ y ∈ Ioc x b, 0 < f y := by
  obtain ⟨z,hz,hfz⟩ := intermediate_value_Icc hab hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨ha,hb.le⟩)
  have hc : IsCompact (Icc a b ∩ {x | f x = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨x,hx,hm⟩ := hc.exists_isMaxOn ⟨z,hz,hfz⟩ continuousOn_id
  have fx : f x = 0 := hx.2
  refine ⟨x,⟨hx.1.1,lt_of_le_of_ne hx.1.2 (by rintro rfl; linarith)⟩,fx,?_⟩
  intro y hy
  by_contra! h
  obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc hy.2 hf.continuousOn
    (show (0 : ℝ) ∈ Icc (f y) (f b) from ⟨h,hb.le⟩)
  have ux : u ≤ x := hm (show u ∈ Icc a b ∩ {x | f x = 0} from
    ⟨⟨hx.1.1.trans (hy.1.le.trans hu.1),hu.2⟩,hfu⟩)
  exact (hy.1.trans_le hu.1).not_ge ux

private lemma positive_of_crossings {f g : ℝ → ℝ} {a b : ℝ}
    (df : ∀ x, HasDerivAt f (g x) x) (hb : 0 < f b)
    (hz : ∀ x ∈ Ico a b, f x = 0 → g x < 0) :
    ∀ x ∈ Icc a b, 0 < f x := by
  intro x hx
  by_contra! h
  obtain ⟨z,hz',hfz,hpos⟩ := last_zero (continuous_iff_continuousAt.mpr
    fun t => (df t).continuousAt) hx.2 h hb
  exact (hz z ⟨hx.1.trans hz'.1,hz'.2⟩ hfz).not_ge
    (from_right hz'.2 (df z) (fun y hy => hfz.le.trans (hpos y hy).le))

private lemma increasing {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Icc a b, ∃ c : ℝ, HasDerivAt f c x ∧ 0 ≤ c) : f a ≤ f b := by
  have m : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · intro x hx
      obtain ⟨_,dh,_⟩ := h x hx
      exact dh.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨_,dh,_⟩ := h x (interior_subset hx)
      exact dh.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨_,dh,hd⟩ := h x (interior_subset hx)
      rwa [dh.deriv]
  exact m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma ode_slope (e : Equation d L Y U V W) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    x*(1-x)*W x + (3-(d+4)*x)/2*V x + (L-d/2)*U x = 0 := by
  have i := hasDerivAt_id' x
  have h := (((i.fun_mul (i.const_sub 1)).fun_mul (e.dv x)).fun_add
    ((((i.const_mul d).const_sub 1).div_const 2).fun_mul (e.du x))).fun_add
    ((e.dy x).const_mul L)
  have h' : HasDerivAt
      (fun t => t*(1-t)*V t + (1-d*t)/2*U t + L*Y t)
      (x*(1-x)*W x + (3-(d+4)*x)/2*V x + (L-d/2)*U x) x :=
    h.congr_deriv (by ring)
  have h0 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ))
      (x*(1-x)*W x + (3-(d+4)*x)/2*V x + (L-d/2)*U x) (Icc 0 1) x :=
    h'.hasDerivWithinAt.congr_of_mem (fun t ht => (e.ode t ht).symm) hx
  simpa using (h0.derivWithin (uniqueDiffOn_Icc_zero_one x hx)).symm

/-- Both energies have a derivative with just one square. -/
private lemma energy_deriv {A B C x : ℝ} {f g : ℝ → ℝ} {v : ℝ}
    (df : HasDerivAt f (g x) x) (dg : HasDerivAt g v x)
    (ode : x*(1-x)*v + (A-B*x)/2*g x + C*f x = 0) :
    HasDerivAt (fun t => t*(1-t)*(g t)^2 + C*(f t)^2)
      ((1-A+(B-2)*x)*(g x)^2) x := by
  have i := hasDerivAt_id' x
  have h := ((i.fun_mul (i.const_sub 1)).fun_mul (dg.fun_pow 2)).fun_add
    ((df.fun_pow 2).const_mul C)
  apply h.congr_deriv
  norm_num
  linear_combination 2 * g x * ode

private lemma energy (e : Equation d L Y U V W) (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    a*(1-a)*(U a)^2 + L*(Y a)^2 ≤ b*(1-b)*(U b)^2 + L*(Y b)^2 := by
  refine increasing (f := fun t => t*(1-t)*(U t)^2 + L*(Y t)^2) hab ?_
  intro x hx
  have hx0 := ha.trans hx.1
  refine ⟨_,energy_deriv (e.dy x) (e.du x) (e.ode x ⟨hx0,hx.2.trans hb⟩),?_⟩
  exact mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (sub_nonneg.mpr hd) hx0))
    (sq_nonneg _)

private lemma slope_energy (e : Equation d L Y U V W) (hd : 2 ≤ d)
    {a b : ℝ} (ha : 0 ≤ a) (hm : 2 ≤ (d+2)*a) (hab : a ≤ b) (hb : b ≤ 1) :
    a*(1-a)*(V a)^2 + (L-d/2)*(U a)^2 ≤
      b*(1-b)*(V b)^2 + (L-d/2)*(U b)^2 := by
  refine increasing (f := fun t => t*(1-t)*(V t)^2 + (L-d/2)*(U t)^2) hab ?_
  intro x hx
  refine ⟨_,energy_deriv (e.du x) (e.dv x)
    (ode_slope e x ⟨ha.trans hx.1,hx.2.trans hb⟩),?_⟩
  exact mul_nonneg (by linarith only [hm,mul_le_mul_of_nonneg_left hx.1 (show 0 ≤ d+2 by linarith)]) (sq_nonneg _)

private lemma endpoint (e : Equation d L Y U V W) :
    (d-1)*U 1 = 2*L := by
  have h := e.ode 1 (right_mem_Icc.mpr zero_le_one)
  rw [e.one] at h
  linarith

/-- Comparison with the quadratic mode produces a last zero. -/
lemma last_root (e : Equation d L Y U V W) (hd : 2 ≤ d) (hL : d+2 ≤ L) :
    ∃ r ∈ Ico (5/(d+4)) 1, Y r = 0 ∧ ∀ y ∈ Ioc r 1, 0 < Y y := by
  have hd4 : 0 < d+4 := by linarith
  have hd2 : 0 < d+2 := by linarith
  have h1 : 0 < d-1 := by linarith
  have cY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (e.dy t).continuousAt
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun t => (e.du t).continuousAt
  have yp : 0 < Y 1 := by rw [e.one]; norm_num
  let a := 5/(d+4)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a < 1 := (div_lt_iff₀ hd4).mpr (by linarith)
  let G : ℝ → ℝ := fun x => (d+4)*(d+2)*x^2 - 6*(d+2)*x + 3
  let P : ℝ → ℝ := fun x => 2*(d+4)*(d+2)*x - 6*(d+2)
  let C := 2*(d+4)*(d+2)
  have g0 : G a ≤ 0 := by
    unfold G a
    field_simp
    nlinarith
  have g1 : G 1 = (d+1)*(d-1) := by unfold G; ring
  have gp : 0 < G 1 := by rw [g1]; exact mul_pos (by linarith) h1
  have dg (x) : HasDerivAt G (P x) x := by
    have h := (((hasDerivAt_pow 2 x).const_mul ((d+4)*(d+2))).fun_sub
      ((hasDerivAt_id' x).const_mul (6*(d+2)))).add_const 3
    exact h.congr_deriv (by unfold P; norm_num <;> ring)
  have dp (x) : HasDerivAt P C x := by
    exact (((hasDerivAt_id' x).const_mul C).sub_const (6*(d+2))).congr_deriv
      (by ring)
  have gode (x : ℝ) : x*(1-x)*C + (1-d*x)/2*P x + (d+2)*G x = 0 := by
    unfold C P G
    ring
  have cG : Continuous G := continuous_iff_continuousAt.mpr fun t => (dg t).continuousAt
  have cP : Continuous P := continuous_iff_continuousAt.mpr fun t => (dp t).continuousAt
  obtain ⟨s,hs,hgs,hpos⟩ := last_zero cG ha1.le g0 gp
  have hno : ∃ z ∈ Icc a 1, Y z ≤ 0 := by
    by_contra! hY
    let J : ℝ → ℝ := fun x => U x*G x - P x*Y x
    have cj : Continuous J := (cU.mul cG).sub (cP.mul cY)
    have dj (x) : HasDerivAt J (V x*G x - C*Y x) x :=
      (((e.du x).fun_mul (dg x)).fun_sub ((dp x).fun_mul (e.dy x))).congr_deriv
        (by ring)
    have ps : 0 < P s := by
      have t : 5 ≤ s*(d+4) := (div_le_iff₀ hd4).mp hs.1
      unfold P
      nlinarith only [hd2,mul_le_mul_of_nonneg_right t hd2.le]
    have js : J s < 0 := by
      unfold J
      rw [hgs,mul_zero]
      exact sub_neg.mpr (mul_pos ps (hY s ⟨hs.1,hs.2.le⟩))
    have j1 : 0 ≤ J 1 := by
      unfold J
      rw [g1,e.one,show P 1 = 2*(d+2)*(d+1) by unfold P; ring]
      linarith only [congrArg (fun z => z*(d+1)) (endpoint e),
        mul_le_mul_of_nonneg_right hL (show 0 ≤ d+1 by linarith)]
    obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a := s) (b := (1:ℝ))).exists_isMinOn
      ⟨s,left_mem_Icc.mpr hs.2.le⟩ cj.continuousOn
    have jx : J x < 0 := lt_of_le_of_lt (hm (left_mem_Icc.mpr hs.2.le)) js
    have hx1 : x < 1 := lt_of_le_of_ne hx.2 (by rintro rfl; linarith)
    have hx0 := ha.trans_le (hs.1.trans hx.1)
    have hxG : 0 ≤ G x := by
      rcases hx.1.eq_or_lt with rfl | hlt
      · exact hgs.ge
      exact (hpos x ⟨hlt,hx.2⟩).le
    have dh : 0 ≤ V x*G x - C*Y x := from_right hx1 (dj x)
      (fun y hy => hm ⟨hx.1.trans hy.1.le,hy.2⟩)
    have tx : 5 ≤ x*(d+4) := (div_le_iff₀ hd4).mp (hs.1.trans hx.1)
    have ax : 0 < d*x-1 := by nlinarith [hx1]
    have eq : 2*(x*(1-x))*(V x*G x - C*Y x) =
        (d*x-1)*J x - 2*(L-(d+2))*Y x*G x := by
      unfold J
      linear_combination 2 * G x * e.ode x ⟨hx0.le,hx.2⟩ - 2 * Y x * gode x
    have yx := hY x ⟨hs.1.trans hx.1,hx.2⟩
    have ht : 0 ≤ 2*(x*(1-x))*(V x*G x - C*Y x) :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hx0.le (sub_nonneg.mpr hx.2))) dh
    have hl : 0 ≤ L-(d+2) := sub_nonneg.mpr hL
    linarith only [eq,ht,mul_neg_of_pos_of_neg ax jx,
      show 0 ≤ 2*(L-(d+2))*Y x*G x by positivity]
  obtain ⟨z,hz,hYz⟩ := hno
  obtain ⟨r,hr,hzero,hp⟩ := last_zero cY hz.2 hYz yp
  exact ⟨r,⟨hz.1.trans hr.1,hr.2⟩,hzero,hp⟩

private lemma root_geometry (hd : 2 ≤ d) (hr : 5/(d+4) ≤ r) (hr1 : r < 1) :
    0 < r ∧ 1 < d*r ∧ 2 ≤ (d+2)*r := by
  have h4 : 0 < d+4 := by linarith
  have h5 := (div_le_iff₀ h4).mp hr
  exact ⟨lt_of_lt_of_le (by positivity) hr, by nlinarith, by nlinarith⟩

/-- Positivity of the first two derivatives to the right of the last zero. -/
private lemma right_derivatives (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) (hr : 5/(d+4) ≤ r) (hr1 : r < 1)
    (hpos : ∀ x ∈ Ioc r 1, 0 < Y x) :
    (∀ x ∈ Ioc r 1, 0 < U x) ∧ (∀ x ∈ Ioc r 1, 0 < V x) := by
  obtain ⟨hr0,_,_⟩ := root_geometry hd hr hr1
  have l0 : 0 < L := by linarith
  have l' : 0 < L-d/2 := by linarith
  have u1 : 0 < U 1 := by
    by_contra! h
    linarith only [l0,endpoint e,mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ d-1 by linarith) h]
  have v1 : 0 < V 1 := by
    by_contra! h
    have eq := ode_slope e 1 (right_mem_Icc.mpr zero_le_one)
    linarith only [eq,mul_pos l' u1,mul_nonneg_of_nonpos_of_nonpos
      (show 3-(d+4)*1 ≤ 0 by linarith) h]
  have u (x) (hx : x ∈ Ioc r 1) : 0 < U x := by
    refine positive_of_crossings (a := x) (e.du) u1 ?_ x (left_mem_Icc.mpr hx.2)
    intro y hy hzero
    have hyr := hx.1.trans_le hy.1
    have hy0 := hr0.trans hyr
    have eq := e.ode y ⟨hy0.le,hy.2.le⟩
    rw [hzero] at eq
    by_contra! h
    linarith only [eq,mul_pos l0 (hpos y ⟨hyr,hy.2.le⟩),
      mul_nonneg (mul_nonneg hy0.le (sub_nonneg.mpr hy.2.le)) h]
  refine ⟨u,?_⟩
  intro x hx
  refine positive_of_crossings (a := x) (e.dv) v1 ?_ x (left_mem_Icc.mpr hx.2)
  intro y hy hzero
  have hyr := hx.1.trans_le hy.1
  have hy0 := hr0.trans hyr
  have eq := ode_slope e y ⟨hy0.le,hy.2.le⟩
  rw [hzero] at eq
  by_contra! h
  linarith only [eq,mul_pos l' (u y ⟨hyr,hy.2.le⟩),
    mul_nonneg (mul_nonneg hy0.le (sub_nonneg.mpr hy.2.le)) h]

private lemma right_tangent (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) (hr : 5/(d+4) ≤ r) (hr1 : r < 1)
    (hz : Y r = 0) (hpos : ∀ x ∈ Ioc r 1, 0 < Y x) :
    d-1 ≤ 2*L*(1-r) ∧ ∀ x ∈ Icc r 1, U r * (x-r) ≤ Y x := by
  obtain ⟨_,vpos⟩ := right_derivatives e hd hL hr hr1 hpos
  have cU : Continuous U := continuous_iff_continuousAt.mpr fun t => (e.du t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (e.dy t).continuousAt
  have umono : MonotoneOn U (Icc r 1) := by
    intro a ha b hb hab
    rcases hab.eq_or_lt with rfl | hab'
    · exact le_rfl
    obtain ⟨x,hx,t⟩ := exists_hasDerivAt_eq_slope U V hab' cU.continuousOn
      (fun y _ => e.du y)
    have pos := vpos x ⟨ha.1.trans_lt hx.1,hx.2.le.trans hb.2⟩
    have eq := (eq_div_iff (sub_ne_zero.mpr hab'.ne')).mp t
    linarith only [eq,mul_pos pos (sub_pos.mpr hab')]
  have mv (y : ℝ) (hy : r < y) : ∃ x ∈ Ioo r y, U x * (y-r) = Y y := by
    obtain ⟨x,hx,t⟩ := exists_hasDerivAt_eq_slope Y U hy cY.continuousOn
      (fun z _ => e.dy z)
    rw [hz,sub_zero] at t
    exact ⟨x,hx,(eq_div_iff (sub_ne_zero.mpr hy.ne')).mp t⟩
  constructor
  · obtain ⟨x,hx,eq⟩ := mv 1 hr1
    rw [e.one] at eq
    have uv := umono (show x ∈ Icc r 1 from ⟨hx.1.le,hx.2.le⟩)
      (right_mem_Icc.mpr hr1.le) hx.2.le
    calc
      d-1 = (d-1)*(U x*(1-r)) := by rw [eq,mul_one]
      _ ≤ (d-1)*(U 1*(1-r)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right uv (sub_nonneg.mpr hr1.le)) (by linarith)
      _ = 2*L*(1-r) := by rw [← mul_assoc,endpoint e]
  · intro y hy
    rcases hy.1.eq_or_lt with rfl | lt
    · simp [hz]
    obtain ⟨x,hx,eq⟩ := mv y lt
    have uv := umono (left_mem_Icc.mpr hr1.le)
      (show x ∈ Icc r 1 from ⟨hx.1.le,hx.2.le.trans hy.2⟩) hx.1.le
    exact (mul_le_mul_of_nonneg_right uv (sub_nonneg.mpr lt.le)).trans eq.le

private lemma small_gap (hd : 2 ≤ d) (hL : d+2 ≤ L)
    (hr : 5/(d+4) ≤ r) (hr1 : r < 1) {y : ℝ} (hy : (d+2)*y ≤ 2) :
    r*(1-r) ≤ L*(r-y)^2 := by
  have d0 : 0 < d := by linarith
  have d2 : 0 < d+2 := by linarith
  have d4 : 0 < d+4 := by linarith
  have h5 := (div_le_iff₀ d4).mp hr
  have h5' : 5 ≤ (d+3)*(r*(d+4)) :=
    h5.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have gap := mul_nonneg (mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h5')) d2.le
  have base : (d+2)*(r*(1-r)) ≤ ((d+2)*r-2)^2 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos d4)).mp
    linarith only [gap,show 0 ≤ 4*d^2 + 7*d + 14 by positivity]
  have rr := (root_geometry hd hr hr1).2.2
  have sq := pow_le_pow_left₀ (sub_nonneg.mpr rr)
    (show (d+2)*r-2 ≤ (d+2)*(r-y) by linarith only [hy]) 2
  apply le_trans _ (mul_le_mul_of_nonneg_right hL (sq_nonneg (r-y)))
  apply (mul_le_mul_iff_right₀ d2).mp
  linarith only [base,sq]

private lemma small_tangent (e : Equation d L Y U V W) (hd : 2 ≤ d) (hL : d+2 ≤ L)
    (hr : 5/(d+4) ≤ r) (hr1 : r < 1) (hz : Y r = 0) (hu : 0 ≤ U r)
    {y : ℝ} (hy0 : 0 ≤ y) (hyr : y ≤ r) (hy : (d+2)*y ≤ 2) :
    U r * (y-r) ≤ Y y := by
  have en := energy e hd hy0 hyr hr1.le
  rw [hz] at en
  have part := mul_nonneg (mul_nonneg hy0 (sub_nonneg.mpr (hyr.trans hr1.le))) (sq_nonneg (U y))
  have gap := mul_le_mul_of_nonneg_right (small_gap hd hL hr hr1 hy) (sq_nonneg (U r))
  have L0 : 0 < L := by linarith
  have cmp : -Y y ≤ U r*(r-y) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0)
      (mul_nonneg hu (sub_nonneg.mpr hyr))
    apply (mul_le_mul_iff_right₀ L0).mp
    linarith only [en,part,gap]
  linarith only [cmp]

/-- Compare squared numerators of the two curvature estimates, without square roots. -/
private lemma curvature_weight (hd : 2 ≤ d) (hr : 5/(d+4) ≤ r)
    (hr1 : r < 1) (hgap : d-1 ≤ 2*L*(1-r)) {x : ℝ} (hx : x ≤ r) :
    (d*r-1)^2 * (x*(1-x)) ≤
      (d*r-1+(2*L-d)*(r-x))^2 * (r*(1-r)) := by
  obtain ⟨r0,dr,_⟩ := root_geometry hd hr hr1
  have g : 0 ≤ 4*L*r*(1-r)-(d-2)*r-1 := by
    linarith only [dr,mul_le_mul_of_nonneg_right hgap r0.le]
  have t1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr dr.le)) g
  have t2 := mul_nonneg (sq_nonneg (r-x))
    (add_nonneg (mul_nonneg (sq_nonneg (2*L-d))
      (mul_nonneg r0.le (sub_nonneg.mpr hr1.le))) (sq_nonneg (d*r-1)))
  linarith only [t1,t2]

private lemma critical_tangent (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) (hr : 5/(d+4) ≤ r) (hr1 : r < 1)
    (hz : Y r = 0) (hu : 0 ≤ U r) (hgap : d-1 ≤ 2*L*(1-r))
    {x : ℝ} (hx0 : 0 ≤ x) (hxr : x ≤ r) (hm : 2 ≤ (d+2)*x) (hx : U x = U r) :
    U r * (x-r) ≤ Y x := by
  obtain ⟨r0,dr,_⟩ := root_geometry hd hr hr1
  have hrr : 0 < r*(1-r) := mul_pos r0 (sub_pos.mpr hr1)
  have hxx : 0 ≤ x*(1-x) := mul_nonneg hx0 (sub_nonneg.mpr (hxr.trans hr1.le))
  have grad := slope_energy e hd hx0 hm hxr hr1.le
  rw [hx] at grad
  have g : x*(1-x)*(V x)^2 ≤ r*(1-r)*(V r)^2 := by linarith only [grad]
  have eqr := e.ode r ⟨r0.le,hr1.le⟩
  rw [hz] at eqr
  have eq : 2*(r*(1-r))*V r = (d*r-1)*U r := by linarith only [eqr]
  have h2 : 0 ≤ 2*L-d := by linarith
  have w := add_nonneg (sub_nonneg.mpr dr.le) (mul_nonneg h2 (sub_nonneg.mpr hxr))
  by_contra! h
  have eqx := e.ode x ⟨hx0,hxr.trans hr1.le⟩
  rw [hx] at eqx
  have step : (d*r-1+(2*L-d)*(r-x))*U r < 2*(x*(1-x))*V x := by
    linarith only [eqx,mul_lt_mul_of_pos_left h (show 0 < L by linarith)]
  have sq := pow_lt_pow_left₀ step (mul_nonneg w hu) (by decide : (2:ℕ) ≠ 0)
  have cmp := mul_le_mul_of_nonneg_right (curvature_weight hd hr hr1 hgap hxr) (sq_nonneg (U r))
  have aux := mul_le_mul_of_nonneg_left g (show 0 ≤ 4*(x*(1-x))*(r*(1-r)) by
    exact mul_nonneg (mul_nonneg (by norm_num) hxx) hrr.le)
  have eq2 : (2*(r*(1-r))*V r)^2 * (x*(1-x)) = ((d*r-1)*U r)^2 * (x*(1-x)) := by
    rw [eq]
  linarith only [cmp,eq2,aux,mul_lt_mul_of_pos_right sq hrr]

/-- At the largest root, the tangent bounds the entire graph from below. -/
theorem bound_at_last_zero (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) (hr : 5/(d+4) ≤ r) (hr1 : r < 1)
    (hz : Y r = 0) (hpos : ∀ x ∈ Ioc r 1, 0 < Y x) :
    0 ≤ U r ∧ ∀ x ∈ Icc (0:ℝ) 1, U r * (x-r) ≤ Y x := by
  have hu := from_right hr1 (e.dy r) (fun x hx => hz.le.trans (hpos x hx).le)
  obtain ⟨gap,above⟩ := right_tangent e hd hL hr hr1 hz hpos
  refine ⟨hu,?_⟩
  intro y hy
  rcases le_total r y with hry | hyr
  · exact above y ⟨hry,hy.2⟩
  let F : ℝ → ℝ := fun t => Y t - U r*(t-r)
  have dh (t) : HasDerivAt F (U t-U r) t :=
    ((e.dy t).fun_sub (((hasDerivAt_id' t).sub_const r).const_mul (U r))).congr_deriv
      (by ring)
  have cf : Continuous F := continuous_iff_continuousAt.mpr fun t => (dh t).continuousAt
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := r)).exists_isMinOn
    ⟨y,hy.1,hyr⟩ cf.continuousOn
  have bound : U r*(x-r) ≤ Y x := by
    rcases le_or_gt ((d+2)*x) 2 with h | h
    · exact small_tangent e hd hL hr hr1 hz hu hx.1 hx.2 h
    rcases hx.2.eq_or_lt with heq | hxr
    · simp [heq,hz]
    have hx0 : 0 < x := hx.1.lt_of_ne (by rintro heq; rw [← heq] at h; norm_num at h)
    have crit := (hm.isLocalMin (Icc_mem_nhds hx0 hxr)).hasDerivAt_eq_zero (dh x)
    exact critical_tangent e hd hL hr hr1 hz hu gap hx.1 hx.2 h.le (sub_eq_zero.mp crit)
  have cmp : F x ≤ F y := hm ⟨hy.1,hyr⟩
  exact sub_nonneg.mp ((sub_nonneg.mpr bound).trans cmp)

/-- A tangent lower bound with a nonnegative slope. The value of r can be
bounded by any estimate giving strict positivity beyond the estimate. -/
theorem exists_tangent (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) :
    ∃ r ∈ Ico (5/(d+4)) 1, Y r = 0 ∧ 0 ≤ U r ∧
      ∀ x ∈ Icc (0:ℝ) 1, U r * (x-r) ≤ Y x := by
  obtain ⟨r,hr,hz,hp⟩ := last_root e hd hL
  exact ⟨r,hr,hz,bound_at_last_zero e hd hL hr.1 hr.2 hz hp⟩

/-- Application with an external upper bound R on the largest zero. -/
theorem minorant (e : Equation d L Y U V W)
    (hd : 2 ≤ d) (hL : d+2 ≤ L) (R : ℝ)
    (hR : ∀ y ∈ Icc (0:ℝ) 1, R < y → 0 < Y y) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ Icc (0:ℝ) 1, a*(x-R) ≤ Y x := by
  obtain ⟨r,hr,hz,ha,h⟩ := exists_tangent e hd hL
  have hr0 := (root_geometry hd hr.1 hr.2).1
  have hrR : r ≤ R := le_of_not_gt fun t => (hR r ⟨hr0.le,hr.2.le⟩ t).ne' hz
  exact ⟨U r,ha,fun x hx =>
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hrR x) ha).trans (h x hx)⟩

end EvenZonalTangent

namespace EvenZonalTangent

open Set

/-- Weaker location estimate valid without a separate bound on the zeros. -/
theorem endpoint_minorant {d L : ℝ} {Y U V W : ℝ → ℝ}
    (e : Equation d L Y U V W) (hd : 2 ≤ d) (hL : d+2 ≤ L) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ Icc (0:ℝ) 1, a*(x-(1-(d-1)/(2*L))) ≤ Y x := by
  obtain ⟨r,hr,hz,hp⟩ := last_root e hd hL
  obtain ⟨ha,h⟩ := bound_at_last_zero e hd hL hr.1 hr.2 hz hp
  have gap := (right_tangent e hd hL hr.1 hr.2 hz hp).1
  have q : (d-1)/(2*L) ≤ 1-r :=
    (div_le_iff₀ (show 0 < 2*L by linarith)).mpr (by linarith only [gap])
  have u : r ≤ 1-(d-1)/(2*L) := by linarith only [q]
  exact ⟨U r,ha,fun x hx =>
    (mul_le_mul_of_nonneg_left (sub_le_sub_left u x) ha).trans (h x hx)⟩

end EvenZonalTangent

open Finset ZonalShift DesignMass Polynomial
namespace DesignEvenLine
set_option maxHeartbeats 2400000
set_option maxRecDepth 4800

lemma ordinary (d : ℕ) (hd : 2 ≤ d) (k : ℕ) :
    ∃ P : ℝ[X], ∀ x : ℝ, spherical_zonal_term d k x=x^(k%2)*P.eval (x^2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
  match k with
  | 0 =>
    refine ⟨1,?_⟩
    intro x
    simp [(spherical_zonal_term_one d 0 hd).2]
  | 1 =>
    refine ⟨1,?_⟩
    intro x
    have h := mulZ d 0 hd x
    simp [up,(spherical_zonal_term_one d 0 hd).2] at h
    simpa using h.symm
  | k+2 =>
    obtain ⟨P,p⟩ := ih (k+1) (by omega)
    obtain ⟨Q,q⟩ := ih k (by omega)
    let u := up d (k+1)
    have hu : u ≠ 0 := (ups d (k+1) hd).1.ne'
    refine ⟨C u⁻¹*(X^((k+1)%2)*P-C (1-u)*Q),?_⟩
    intro x
    have h := mulZ d (k+1) hd x
    change x*spherical_zonal_term d (k+1) x =
      u*spherical_zonal_term d (k+2) x + (1-u)*spherical_zonal_term d k x at h
    rw [p,q] at h
    simp only [eval_mul,eval_C,eval_sub,eval_pow,eval_X]
    apply mul_left_cancel₀ hu
    have eq : u*(x^((k+2)%2)*(u⁻¹*((x^2)^((k+1)%2)*P.eval (x^2)-(1-u)*Q.eval (x^2)))) =
        x^((k+2)%2)*((x^2)^((k+1)%2)*P.eval (x^2)-(1-u)*Q.eval (x^2)) := by
      rw [mul_left_comm u,mul_inv_cancel_left₀ hu]
    rw [eq]
    rcases (show k%2=0 ∨ k%2=1 by omega) with a|a
    · rw [show (k+1)%2=1 by omega,a] at h
      rw [show (k+1)%2=1 by omega,show (k+2)%2=0 by omega]
      linear_combination -h
    rw [show (k+1)%2=0 by omega,a] at h
    rw [show (k+1)%2=0 by omega,show (k+2)%2=1 by omega]
    linear_combination -h

lemma derivative_match (P R : ℝ[X])
    (eq : ∀ x : ℝ, R.eval ((1+x)/2)=P.eval (x^2)) (x : ℝ) :
    R.derivative.eval ((1+x)/2)/2 = P.derivative.eval (x^2)*(2*x) ∧
    R.derivative.derivative.eval ((1+x)/2)/4 =
     P.derivative.derivative.eval (x^2)*(2*x)^2 + 2*P.derivative.eval (x^2) := by
  have a (y : ℝ) : HasDerivAt (fun t : ℝ => (1+t)/2) (1/2) y := by
    simpa using (((hasDerivAt_id' y).const_add 1).div_const 2)
  have b (y : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2*y) y := by
    have q := (hasDerivAt_id' y).pow 2
    change HasDerivAt (fun t : ℝ => t^2) _ y at q
    simpa using q
  have first (y : ℝ) : R.derivative.eval ((1+y)/2)/2 = P.derivative.eval (y^2)*(2*y) := by
    have v : HasDerivAt (fun t : ℝ => R.eval ((1+t)/2)) (R.derivative.eval ((1+y)/2)*(1/2)) y :=
      (R.hasDerivAt _).comp y (a y)
    rw [show (fun t : ℝ => R.eval ((1+t)/2))=(fun t => P.eval (t^2)) from funext eq] at v
    convert v.unique ((P.hasDerivAt _).comp y (b y)) using 1
    ring
  refine ⟨first x,?_⟩
  have h : HasDerivAt (fun t : ℝ => R.derivative.eval ((1+t)/2)/2)
      (R.derivative.derivative.eval ((1+x)/2)*(1/2)/2) x :=
    ((R.derivative.hasDerivAt _).comp x (a x)).div_const 2
  rw [show (fun t : ℝ => R.derivative.eval ((1+t)/2)/2) =
      (fun t => P.derivative.eval (t^2)*(2*t)) from funext first] at h
  have g : HasDerivAt (fun t : ℝ => 2*t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
  have h' := h.unique (((P.derivative.hasDerivAt _).comp x (b x)).mul g)
  dsimp only [Function.comp_apply] at h'
  linear_combination h'

lemma equation (d k : ℕ) (hd : 2 ≤ d) (P : ℝ[X])
    (eq : ∀ x : ℝ, spherical_zonal_term d k x=P.eval (x^2)) :
    EvenZonalTangent.Equation d ((k:ℝ)*(k+d-2)/4) (fun x => P.eval x)
      (fun x => P.derivative.eval x) (fun x => P.derivative.derivative.eval x)
      (fun x => P.derivative.derivative.derivative.eval x) := by
  have val (x : ℝ) := (value d k x).trans (eq x)
  refine ⟨P.hasDerivAt,P.derivative.hasDerivAt,P.derivative.derivative.hasDerivAt,?_,?_⟩
  · simpa using (val 1).symm.trans (by simpa using ZonalShift.norm d k hd)
  intro y hy
  let x := Real.sqrt y
  have sq : x^2=y := Real.sq_sqrt hy.1
  rw [←sq]
  have e := congrArg (Polynomial.eval ((1+x)/2)) (eig d k hd)
  simp only [JF.L,JF.σ,JF.τ,eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_neg,val] at e
  obtain ⟨a,b⟩ := derivative_match P (mode d k) val x
  linear_combination e/4+((d:ℝ)-1)*x/4*a - (1-x^2)/4*b

lemma support (d k : ℕ) (hd : 2 ≤ d) (hk : 4 ≤ k) (ev : k%2=0)
    (R : ℝ) (hR : ∀ t : ℝ, |t| ≤ 1 → R < t^2 → 0 < spherical_zonal_term d k t) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ t : ℝ, |t| ≤ 1 → a*(t^2-R) ≤ spherical_zonal_term d k t := by
  obtain ⟨P,e⟩ := ordinary d hd k
  simp only [ev,pow_zero,one_mul] at e
  have dr : (2:ℝ) ≤ d := by exact_mod_cast hd
  have kr : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hl : (d:ℝ)+2 ≤ k*(k+d-2)/4 := by
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-4 by linarith) (show 0 ≤ (k:ℝ)+d+2 by linarith)]
  obtain ⟨a,na,tg⟩ := EvenZonalTangent.minorant (equation d k hd P e) dr hl R (by
    intro y hy h
    have z := hR (Real.sqrt y) (by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_one.mpr hy.2) (by rwa [Real.sq_sqrt hy.1])
    rwa [e,Real.sq_sqrt hy.1] at z)
  refine ⟨a,na,fun t ht => ?_⟩
  rw [e]
  exact tg _ ⟨sq_nonneg _,by nlinarith [(abs_le.mp ht).1,(abs_le.mp ht).2]⟩

lemma from_second (d p m k : ℕ) (hd : 2 ≤ d) (hp : 4 ≤ p)
    (hm : p ≤ m) (hk : 4 ≤ k) (kp : k ≤ p) (ev : k%2=0)
    (f : ℕ → ℝ) (hf : f 0=1) (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1))
    (R : ℝ) (hR : ∀ t : ℝ, |t| ≤ 1 → R < t^2 → 0 < spherical_zonal_term d k t)
    (hu : (d*R-1)*((p:ℝ)+d-1)*(p+d+2) ≤ (d-1)*(p-1)*(p+2)) : 0 ≤ f k := by
  have lo := spherical_design_lp_second_lower d p m hd (by omega) hm f hf ht hF best
  have dr : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have pr : 4 ≤ (p:ℝ) := by exact_mod_cast hp
  have den : 0 < ((p:ℝ)+d-1)*(p+d+2) := mul_pos (by linarith) (by linarith)
  have ss := DesignFourth.second d hd
  have hb : d*R ≤ 1+((d:ℝ)-1)*(DesignMass.scale d 2*f 2) := by
    apply le_of_mul_le_mul_right _ (mul_pos den (show 0 < (d:ℝ)+2 by positivity))
    linear_combination lo + ((d:ℝ)+2)*hu - ((p:ℝ)+d-1)*(p+d+2)*f 2*ss
  let g (k : ℕ) := if k ≤ m then f k else 0
  let F := spherical_zonal_series d m f
  have e : spherical_zonal_series d m g = F := funext (DesignMass.extend d m m le_rfl f)
  have mom (j : ℕ) (hj : j ≤ m) :
      Rep d (fun z => spherical_zonal_term d j z * F z) (DesignMass.scale d j * f j) := by
    have q := DesignMass.product d j hd m g (fun i hi => if_neg (by omega))
    rwa [e,show g j=f j from if_pos hj] at q
  have f0 : Rep d F 1 := ⟨m,f,hf,fun _ => rfl⟩
  obtain ⟨a,na,lin⟩ := support d k hd hk ev R hR
  have nr := DesignMass.add d (mom 2 (by omega)) f0 ((d:ℝ)-1) (1-d*R)
  have pos := DesignMass.positive d hd
    (DesignMass.add d (mom k (by omega)) nr (d:ℝ) (-a)) (by
      intro z hz
      have nn := mul_nonneg (mul_nonneg (show 0 ≤ (d:ℝ) by positivity)
        (sub_nonneg.mpr (lin z hz))) (hF z hz)
      change 0 ≤ (d:ℝ)*(spherical_zonal_term d k z-a*(z^2-R))*F z at nn
      apply nn.trans
      apply le_of_eq
      linear_combination a*F z*(DesignFourth.evals d hd z).1)
  have v : 0 ≤ ((d:ℝ)-1)*(DesignMass.scale d 2*f 2)+(1-d*R)*1 := by linarith only [hb]
  apply nonneg_of_mul_nonneg_right _ (DesignMass.positiveScale d hd k)
  apply nonneg_of_mul_nonneg_right _ (show 0 < (d:ℝ) by linarith)
  linarith only [pos,mul_nonneg na v]

lemma no_zero (d k : ℕ) (hd : 4 ≤ d) (x : ℝ) (hx : 0 < x)
    (hr : DesignStrip.rate d (k-1) < x^2) :
    0 < spherical_zonal_term d k x := by
  have h2 : 2 ≤ d := by omega
  obtain ⟨_,mono,_⟩ := DesignStrip.weights d hd
  let Z := spherical_zonal_term d
  have q (i : ℕ) (hi : i ≤ k) :
      0 < Z i x ∧ x*Z (i-1) x ≤ 2*up d (i-1)*Z i x ∨ i=0 := by
    induction i with
    | zero => exact .inr rfl
    | succ i ih =>
      left
      rw [Nat.add_sub_cancel]
      have h : x*Z i x = up d i*Z (i+1) x+(1-up d i)*Z (i-1) x := mulZ d i h2 x
      have ip : 0 < Z i x := by
        rcases ih (by omega) with a|a
        · exact a.1
        simp [a,Z,(spherical_zonal_term_one d 0 h2).2]
      have key : 2*(1-up d i)*Z (i-1) x ≤ x*Z i x := by
        rcases ih (by omega) with a|a
        · have hh : DesignStrip.rate d i ≤ x^2 := (mono (show i ≤ k-1 by omega)).trans hr.le
          have rate : DesignStrip.rate d i=4*up d (i-1)*(1-up d i) := by
            cases i with
            | zero => simp [DesignStrip.rate,up]
            | succ i => rfl
          rw [rate] at hh
          apply le_of_mul_le_mul_left _ hx
          linarith only [mul_le_mul_of_nonneg_right hh ip.le,
            mul_le_mul_of_nonneg_left a.2 (sub_nonneg.mpr (ups d i h2).2)]
        rw [a,show up d 0=1 by simp [up],sub_self,mul_zero,zero_mul]
        exact mul_nonneg hx.le (by simpa [a] using ip.le)
      refine ⟨?_,by linarith only [h,key]⟩
      apply pos_of_mul_pos_right _ (ups d i h2).1.le
      linarith only [h,key,mul_pos hx ip]
  rcases q k le_rfl with a|a
  · exact a.1
  simp [a,(spherical_zonal_term_one d 0 h2).2]
end DesignEvenLine

open DesignEvenLine
set_option maxHeartbeats 2400000

theorem spherical_design_lp_even_band (d p m k : ℕ) (hd : 4 ≤ d) (hp : 4 ≤ p)
    (hm : p ≤ m) (hk : 4 ≤ k) (kp : k ≤ p) (ev : k%2=0)
    (f : ℕ → ℝ) (hf : f 0=1) (ht : ∀ j, p < j → j ≤ m → f j ≤ 0)
    (hF : ∀ z, |z| ≤ 1 → 0 ≤ spherical_zonal_series d m f z)
    (best : IsGreatest (spherical_design_lp_values d p) (spherical_zonal_series d m f 1))
    (hu : (d*(4*ZonalShift.up d (k-2)*(1-ZonalShift.up d (k-1)))-1)*
      ((p:ℝ)+d-1)*(p+d+2) ≤ (d-1)*(p-1)*(p+2)) : 0 ≤ f k := by
  have e : DesignStrip.rate d (k-1)=4*up d (k-2)*(1-up d (k-1)) := by
    rw [show k-1=k-2+1 by omega,DesignStrip.rate]
  apply DesignEvenLine.from_second d p m k (by omega) hp hm hk kp ev f hf ht hF best
    (DesignStrip.rate d (k-1)) _ (by rwa [e])
  intro x _ hx
  have pos : 0 < |x| := by
    have m := (DesignStrip.weights d hd).1 (k-1)
    exact abs_pos.mpr (fun h => by rw [h] at hx;linarith)
  have h := no_zero d k hd |x| pos (by rwa [sq_abs])
  rcases le_total 0 x with a|a
  · rwa [abs_of_nonneg a] at h
  simpa [abs_of_nonpos a,parity d k (by omega),ev] using h
