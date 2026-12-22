import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.Op4040DecayingAngularTransport
import AFTD.Kb.Tcs.Op4040LogConvexAngularMidpoint
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Tcs.F

/-!
# op4040_ode_angular_midpoint

Topic: combinatorics   Node: f10b14bb2664

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

In real dimension d at least two take a positive differentiable potential Q on the positive ray with nonpositive derivative. Let V_k be positive for all k. Through degree m assume each V_k is nonincreasing with derivative W_k and second derivative (k(k+d−2)+Q)V_k, and that (k(k+d−2)+Q)V_k²−W_k² tends to zero at infinity. Compose V_k/V_0 with any positive convex change of the positive variable to obtain H_k. For x,y positive the multipliers H_k(x)H_k(y)/H_k((x+y)/2)² in degrees 1 through m, retaining the constant, preserve nonnegativity on the closed interval from minus one to one of every zonal polynomial including any real constant term.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace MixedCurvature
open Real Finset Filter Topology

lemma log_sum (s : Finset ℕ) (c L : ℕ → ℝ) (V W : ℕ → ℝ → ℝ)
    (Q R : ℝ → ℝ)
    (hq : ∀ t : ℝ, 0 < t → HasDerivAt Q (R t) t ∧ R t ≤ 0)
    (hv : ∀ k ∈ s, ∀ t : ℝ, 0 < t → 0 < V k t)
    (dv : ∀ k ∈ s, ∀ t : ℝ, 0 < t → HasDerivAt (V k) (W k t) t)
    (dw : ∀ k ∈ s, ∀ t : ℝ, 0 < t → HasDerivAt (W k) ((L k+Q t)*V k t) t)
    (lim : ∀ k ∈ s, Tendsto (fun t => (L k+Q t)*(V k t)^2-(W k t)^2) atTop (𝓝 0))
    (hc : ∑ k ∈ s, c k = 0)
    (test : ∀ x y : ℝ, 0 < x → x ≤ y →
      (0 ≤ ∑ k ∈ s, c k*(V k y/V k x)) ∧ (0 ≤ ∑ k ∈ s, c k*(V k y/V k x)^2)) :
    let F := fun x => ∑ k ∈ s, c k * log (V k x)
    ConvexOn ℝ (Set.Ioi 0) F ∧ MonotoneOn F (Set.Ioi 0) := by
  let F (x) := ∑ k ∈ s, c k * log (V k x)
  let D (x) := ∑ k ∈ s, c k * (W k x/V k x)
  let E (k y) := (L k+Q y)*(V k y)^2-(W k y)^2
  let H (x y) := ∑ k ∈ s, c k*(E k y/(V k x)^2)
  have dF (x : ℝ) (hx : 0 < x) : HasDerivAt F (D x) x :=
    HasDerivAt.fun_sum (u := s) fun k hk =>
      ((dv k hk x hx).log (hv k hk x hx).ne').const_mul _
  have dD (x : ℝ) (hx : 0 < x) : HasDerivAt D (H x x) x := by
    refine HasDerivAt.fun_sum (u := s) fun k hk => HasDerivAt.const_mul _ ?_
    convert! (dw k hk x hx).div (dv k hk x hx) (hv k hk x hx).ne' using 1
    unfold E; ring
  have pos (x : ℝ) (hx : 0 < x) : 0 ≤ D x := by
    let J (y : ℝ) := ∑ k ∈ s, c k*(V k y/V k x)
    have d : HasDerivAt J (D x) x :=
      HasDerivAt.fun_sum (u:=s) fun k hk => ((dv k hk x hx).div_const _).const_mul _
    have e : J x = 0 := by
      refine Eq.trans (sum_congr rfl fun k hk => ?_) hc
      rw [div_self (hv k hk x hx).ne',mul_one]
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp d).2
    filter_upwards [self_mem_nhdsWithin] with y hy
    change x < y at hy
    rw [slope_def_field,e,sub_zero]
    exact div_nonneg (test x y hx hy.le).1 (sub_nonneg.mpr hy.le)
  have curv (x : ℝ) (hx : 0 < x) : 0 ≤ H x x := by
    have dE (k) (hk : k ∈ s) (t) (ht : 0 < t) :
        HasDerivAt (E k) (R t*(V k t)^2) t := by
      convert! ((((hq t ht).1.const_add (L k)).mul ((dv k hk t ht).pow 2)).sub
        ((dw k hk t ht).pow 2)) using 1
      norm_num
      ring
    have dH (t) (ht : x ≤ t) : HasDerivAt (H x)
        (R t * (∑ k ∈ s, c k * (V k t/V k x)^2)) t := by
      rw [mul_sum]
      refine HasDerivAt.fun_sum (u := s) fun k hk => ?_
      convert! ((dE k hk t (hx.trans_le ht)).div_const ((V k x)^2)).const_mul (c k) using 1
      rw [div_pow]; ring
    have a : AntitoneOn (H x) (Set.Ici x) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _)
      · exact fun t ht => (dH t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (dH t (interior_subset ht)).differentiableAt.differentiableWithinAt
      intro t ht
      have ht' : x ≤ t := interior_subset ht
      rw [(dH t ht').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hq t (hx.trans_le ht')).2 (test x t hx ht').2
    have l : Tendsto (H x) atTop (𝓝 0) := by
      have e : Tendsto (H x) atTop (𝓝 (∑ k ∈ s, c k*((0:ℝ)/(V k x)^2))) :=
        tendsto_finsetSum _ fun k hk => ((lim k hk).div_const _).const_mul _
      simpa using e
    apply le_of_tendsto l
    filter_upwards [eventually_ge_atTop x] with t ht using a (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have cont : ContinuousOn F (Set.Ioi 0) := fun x hx => (dF x hx).continuousAt.continuousWithinAt
  constructor
  · exact convexOn_of_hasDerivWithinAt2_nonneg (f' := D) (f'' := fun x => H x x)
      (convex_Ioi _) cont (fun x hx => (dF x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (dD x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => curv x (interior_subset hx))
  · refine monotoneOn_of_deriv_nonneg (convex_Ioi _) cont
      (fun x hx => (dF x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hh : 0 < x := interior_subset hx
    rw [(dF x hh).deriv]
    exact pos x hh
end MixedCurvature

open Real Finset Filter Topology in
theorem op4040_ode_angular_midpoint (d m : ℕ) (hd : 2 ≤ d)
    (V W : ℕ → ℝ → ℝ) (Q R : ℝ → ℝ)
    (hq : ∀ t : ℝ, 0 < t → 0 < Q t ∧ HasDerivAt Q (R t) t ∧ R t ≤ 0)
    (hv : ∀ k, ∀ t : ℝ, 0 < t → 0 < V k t)
    (ha : ∀ k ≤ m, ∀ s t : ℝ, 0 < s → s ≤ t → V k t ≤ V k s)
    (dv : ∀ k ≤ m, ∀ t : ℝ, 0 < t → HasDerivAt (V k) (W k t) t)
    (dw : ∀ k ≤ m, ∀ t : ℝ, 0 < t →
      HasDerivAt (W k) (((k:ℝ)*(k+d-2)+Q t)*V k t) t)
    (lim : ∀ k ≤ m, Tendsto (fun t => ((k:ℝ)*(k+d-2)+Q t)*(V k t)^2-(W k t)^2) atTop (𝓝 0))
    (ρ : ℝ → ℝ) (pρ : ∀ t : ℝ, 0 < t → 0 < ρ t) (cρ : ConvexOn ℝ (Set.Ioi 0) ρ)
    (f : ℕ → ℝ) (a : ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ a + ∑ k ∈ Icc 1 m, f k * spherical_zonal_term d k z)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (z : ℝ) (hz : |z| ≤ 1) :
    let H := fun k t => V k (ρ t) / V 0 (ρ t)
    0 ≤ a + ∑ k ∈ Icc 1 m, f k * (H k x * H k y / H k ((x+y)/2)^2) * spherical_zonal_term d k z := by
  classical
  let H := fun k t => V k (ρ t) / V 0 (ρ t)
  have hH (k t) (ht : 0 < t) : 0 < H k t := div_pos (hv k _ (pρ t ht)) (hv 0 _ (pρ t ht))
  refine op4040_log_convex_angular_midpoint d m H hH ?_ f a hf x y hx hy z hz
  intro c w hw mn
  let Z := spherical_zonal_term d
  let b := ∑ k ∈ Icc 1 m, c k*Z k w
  let g (k : ℕ) := if k = 0 then -b else c k
  let r (k : ℕ) := g k * Z k w
  have split (u : ℝ) (q : ℕ → ℝ) :
      (∑ k ∈ range (m+1), g k * Z k u * q k) =
      -b*q 0 + ∑ k ∈ Icc 1 m, c k * Z k u * q k := by
    have e : range (m+1)=insert 0 (Icc 1 m) := by
      ext i
      simp only [mem_range,mem_insert,mem_Icc]
      omega
    have z0 : Z 0 u = 1 := by simp [Z,spherical_zonal_term,shifted_jacobi_polynomial]
    rw [e,sum_insert (by simp),z0,mul_one,show g 0 = -b from if_pos rfl]
    refine congrArg (_+·) (sum_congr rfl fun k hk => ?_)
    rw [show g k = c k from if_neg (by have := (mem_Icc.mp hk).1;omega)]
  have sumg (u : ℝ) : (∑ k ∈ range (m+1), g k * Z k u) =
      -b + ∑ k ∈ Icc 1 m, c k * Z k u := by simpa using split u (fun _ => 1)
  have init (u : ℝ) (hu : |u| ≤ 1) : 0 ≤ (∑ k ∈ range (m+1), g k * Z k u) := by
    rw [sumg]
    rw [neg_add_eq_sub]
    exact sub_nonneg.mpr (mn u hu)
  have r0 : (∑ k ∈ range (m+1), r k)=0 := by unfold r; rw [sumg]; exact neg_add_cancel _
  have test (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) :
      (0 ≤ ∑ k ∈ range (m+1), r k*(V k v/V k u)) ∧
      (0 ≤ ∑ k ∈ range (m+1), r k*(V k v/V k u)^2) := by
    have step := op4040_decaying_angular_transport d m hd V W Q (fun t ht => (hq t ht).1)
      (fun k _ => hv k) ha dv dw
    have s1 := step g init u v hu huv
    have s2 := step (fun k => g k * (V k v/V k u)) s1 u v hu huv w hw
    constructor
    · refine (s1 w hw).trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      unfold r Z;ring
    · refine s2.trans (le_of_eq (sum_congr rfl fun k _ => ?_))
      unfold r Z;ring
  have km (k) (hk : k ∈ range (m+1)) : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  let L (k : ℕ) := (k:ℝ)*(k+d-2)
  obtain ⟨cv,mo⟩ := MixedCurvature.log_sum (range (m+1)) r L V W Q R
    (fun t ht => (hq t ht).2) (fun k _ => hv k) (fun k hk => dv k (km k hk))
    (fun k hk => dw k (km k hk)) (fun k hk => lim k (km k hk)) r0 test
  let G (u : ℝ) := ∑ k ∈ range (m+1), r k * log (V k u)
  have cG : ConvexOn ℝ (Set.Ioi 0) (fun u => G (ρ u)) := by
    refine ⟨cρ.1,?_⟩
    intro u hu v hv' α β hα hβ hab
    have u0 := pρ u hu
    have v0 := pρ v hv'
    exact (mo (pρ _ (cρ.1 hu hv' hα hβ hab)) (cv.1 u0 v0 hα hβ hab)
      (cρ.2 hu hv' hα hβ hab)).trans (cv.2 u0 v0 hα hβ hab)
  refine cG.congr ?_
  intro t ht
  change G (ρ t) = _
  unfold G r
  rw [split]
  have e (k : ℕ) : log (H k t) = log (V k (ρ t))-log (V 0 (ρ t)) :=
    Real.log_div (hv k _ (pρ t ht)).ne' (hv 0 _ (pρ t ht)).ne'
  simp only [e,mul_sub,sum_sub_distrib,←sum_mul,Z,b]
  ring
