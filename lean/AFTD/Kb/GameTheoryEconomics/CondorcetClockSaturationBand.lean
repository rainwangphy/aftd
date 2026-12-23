import AFTD.Prelude

/-!
# condorcet_clock_saturation_band

Topic: social_choice   Node: 657af22edeb8

Provenance: helper lemma. OP-4157, IN-2587. The independent-clock obstruction test for the fold approach to https://hexagonmath.org/pdf/2611.00898v1. The 28-component floor law mixture in experiment 74479 motivates producing stationary distributions with a prescribed first arrival time. See state/campaigns/condorcet_four_tools/floor_laws.md.

Write G(x)=A x+B(1−(1−x)⁴) with nonnegative coefficients. Suppose F and H are nondecreasing on [c,t] with c positive and F bounded above by one. At each x the product x G′(F(x)) is at most one. The increase of F on each subinterval is at most the increase of H plus the right endpoint times the increase of G composed with F. If F(c)≤r≤1 and t G′(r)≤1−δ for positive δ, then δ(F(t)−r)≤8(H(t)−H(c)).
-/

open Set
set_option maxHeartbeats 2500000
namespace ClockBand

lemma secant (A B x y : ℝ) (b : 0 ≤ B) (le : x ≤ y) (u : y ≤ 1) :
    4*((A*y+B*(1-(1-y)^4))-(A*x+B*(1-(1-x)^4))) ≤
      (3*(A+4*B*(1-x)^3)+(A+4*B*(1-y)^3))*(y-x) := by
  let p := 1-x
  let q := 1-y
  have q0 : 0 ≤ q := by unfold q; linarith
  have p0 : 0 ≤ p := by unfold p; linarith
  have pq : 0 ≤ p-q := by unfold p q; linarith
  have h : 0 ≤ 4*B*(y-x)*(2*p+q)*p*(p-q) := by
    have : 0 ≤ y-x := by linarith
    positivity
  unfold p q at h
  linarith only [h]

end ClockBand

theorem condorcet_clock_saturation_band
    (A B c t δ r : ℝ) (a : 0 ≤ A) (b : 0 ≤ B)
    (hc : 0 < c) (ct : c ≤ t) (hd : 0 < δ) (hr : r ≤ 1)
    (F H : ℝ → ℝ) (fm : MonotoneOn F (Set.Icc c t))
    (hm : MonotoneOn H (Set.Icc c t)) (ub : ∀ x ∈ Set.Icc c t, F x ≤ 1)
    (base : F c ≤ r)
    (stable : ∀ x ∈ Set.Icc c t, x*(A+4*B*(1-F x)^3) ≤ 1)
    (target : t*(A+4*B*(1-r)^3) ≤ 1-δ)
    (inc : ∀ x ∈ Set.Icc c t, ∀ y ∈ Set.Icc c t, x ≤ y →
      F y-F x ≤ H y-H x+
        y*((A*F y+B*(1-(1-F y)^4))-(A*F x+B*(1-(1-F x)^4)))) :
    δ*(F t-r) ≤ 8*(H t-H c) := by
  let S (v : ℝ) := A+4*B*(1-v)^3
  let G (v : ℝ) := A*v+B*(1-(1-v)^4)
  let w := c*δ/6
  have wp : 0 < w := by unfold w; positivity
  have cap (x y : ℝ) (hx : x ∈ Icc c t) (hy : y ∈ Icc c t) (le : x ≤ y)
      (close : y ≤ x+w) (large : r < F y) : δ*(F y-F x) ≤ 8*(H y-H x) := by
    have posx := hc.trans_le hx.1
    have posy := hc.trans_le hy.1
    have t0 := hc.trans_le ct
    have xp : 0 ≤ S (F x) := by
      unfold S
      have : 0 ≤ 1-F x := sub_nonneg.mpr (ub x hx)
      positivity
    have hr' : 0 ≤ 1-F y := sub_nonneg.mpr (ub y hy)
    have yp : 0 ≤ S (F y) := by unfold S; positivity
    have ys : S (F y) ≤ S r := by
      unfold S
      gcongr
    have upper : y*S (F y) ≤ 1-δ :=
      (mul_le_mul hy.2 ys yp t0.le).trans target
    have adj : c*S (F x) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hx.1 xp).trans (stable x hx)
    have left : 3*(y*S (F x)) ≤ 3+δ/2 := by
      have d := mul_le_mul_of_nonneg_right close xp
      have s : x*S (F x) ≤ 1 := stable x hx
      have e := mul_le_mul_of_nonneg_left adj hd.le
      unfold w at d
      linarith only [d,s,e]
    have gap := sub_nonneg.mpr (fm hx hy le)
    have sum : y*(3*S (F x)+S (F y)) ≤ 4-δ/2 := by linarith only [left,upper]
    have sec : 4*(G (F y)-G (F x)) ≤ (3*S (F x)+S (F y))*(F y-F x) :=
      ClockBand.secant A B _ _ b (fm hx hy le) (ub y hy)
    have step : F y - F x ≤ H y - H x + y*(G (F y)-G (F x)) := inc x hx y hy le
    linarith only [mul_le_mul_of_nonneg_right sum gap,mul_le_mul_of_nonneg_left sec posy.le,step]
  have cover (k : ℕ) : ∀ y ∈ Icc c t, y ≤ c+k*w → δ*(F y-r) ≤ 8*(H y-H c) := by
    induction k with
    | zero =>
      intro y hy ly
      rw [Nat.cast_zero,zero_mul,add_zero] at ly
      have eq := le_antisymm ly hy.1
      subst y
      rw [sub_self,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr base)
    | succ k ih =>
      intro y hy ly
      rcases le_or_gt (F y) r with h|h
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hd.le (sub_nonpos.mpr h))
          (mul_nonneg (by norm_num) (sub_nonneg.mpr (hm ⟨le_rfl,ct⟩ hy hy.1)))
      let x := max c (y-w)
      have xy : x ≤ y := max_le hy.1 (by linarith)
      have hx : x ∈ Icc c t := ⟨le_max_left _ _,xy.trans hy.2⟩
      have l : x ≤ c+k*w := by
        push_cast at ly
        have nonneg : 0 ≤ (k:ℝ)*w := by positivity
        exact max_le (by linarith) (by linarith)
      have z : y ≤ x+w := by linarith [show y-w ≤ x from le_max_right _ _]
      linarith only [ih x hx l,cap x y hx hy xy z h]
  obtain ⟨k,hk⟩ := exists_nat_gt ((t-c)/w)
  exact cover k t ⟨ct,le_rfl⟩ (by linarith [(div_lt_iff₀ wp).mp hk])
