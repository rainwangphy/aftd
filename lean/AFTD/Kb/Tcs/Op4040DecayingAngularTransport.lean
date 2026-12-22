import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.Op3583AllDegreeExpansion
import AFTD.Kb.Tcs.Op3583FisherGram
import AFTD.Kb.Tcs.Op3583AngularAction
import AFTD.Kb.Tcs.Op3583PositiveTransport
import AFTD.Kb.Tcs.Op3950ZonalBridge
import AFTD.Kb.Tcs.ConstantDistancePotentialLinearProgrammingBound
import AFTD.Kb.Tcs.Op3583ExpansionCoefficient
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op4040_decaying_angular_transport

Topic: combinatorics   Node: 74ef04a121d2

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

In dimension at least two let V_k be positive nonincreasing functions on the positive ray through a fixed finite degree. Suppose V_k has derivative W_k with derivative (k(k+d−2)+Q)V_k for a common strictly positive potential Q. For 0<x≤t the multipliers V_k(t)/V_k(x) preserve nonnegativity of a zonal polynomial on the interval from minus one to one.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace MixedPropagation
open Finset Polynomial Filter Topology

lemma angular (d m : ℕ) (hd : 2 ≤ d) (c : ℕ → ℝ) (z : ℝ) (hz : |z| ≤ 1)
    (h : ∀ u : ℝ, |u| ≤ 1 → (∑ k ∈ range (m+1), c k * spherical_zonal_term d k z) ≤
      ∑ k ∈ range (m+1), c k * spherical_zonal_term d k u) :
    (∑ k ∈ range (m+1), c k * ((k:ℝ)*(k+d-2)) * spherical_zonal_term d k z) ≤ 0 := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨H,h0,ha,he⟩ := op3583_all_degree_expansion d hd' m
  obtain ⟨b,hb⟩ := op3950_zonal_bridge d m hd H ha (fun k hk => he k hk 1 le_rfl)
  obtain ⟨P,hP,_⟩ := DistanceAux.AngularEigenbasis d m H ha (fun k hk => he k hk 1 le_rfl)
  let A := ∑ k ∈ range (m+1), C (c k*b k) * (P k).comp (C (2:ℝ)⁻¹*(1+X))
  have ep (w : ℝ) : A.eval w = ∑ k ∈ range (m+1), c k * spherical_zonal_term d k w := by
    simp only [A,eval_finsetSum,eval_mul,eval_C,eval_comp,eval_add,eval_one,eval_X]
    refine sum_congr rfl fun k hk => ?_
    have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
    rw [(hb k hkm).1,hP k hkm,show (2:ℝ)⁻¹*(1+w)=(1+w)/2 by ring]
    ring
  obtain ⟨L,hL,le⟩ := DistanceAux.AngularMinimum d hd' A z hz (fun u hu => by
    rw [ep,ep]; exact h u hu)
  have em : (fun w => A.eval w) = ∑ k ∈ range (m+1), (c k*b k) • H k := by
    funext w
    rw [ep]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_congr rfl fun k hk => ?_
    rw [(hb k (Nat.le_of_lt_succ (mem_range.mp hk))).1]
    ring
  rw [em,map_sum] at le
  refine le_trans (le_of_eq (sum_congr rfl fun k hk => ?_)) le
  have hkm := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [map_smul,smul_eq_mul,ha k hkm _ _ hL,(hb k hkm).1]
  ring

lemma minimum (x t : ℝ) (hx : 0 < x) (ht : x ≤ t) (z : ℝ) (hz : |z| ≤ 1)
    (F B : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun q : ℝ × ℝ => F q.1 q.2) (Set.Ici x ×ˢ Set.Icc (-1:ℝ) 1))
    (C : ℝ) (low : ∀ y, x ≤ y → ∀ r, |r| ≤ 1 → -C ≤ F y r)
    (start : ∀ r, |r| ≤ 1 → 0 ≤ F x r)
    (d : ∀ y, x < y → ∀ r, |r| ≤ 1 → HasDerivAt (fun s => F s r) (B y r) y)
    (second : ∀ y, x < y → ∀ r, |r| ≤ 1 → F y r < 0 →
      (∀ s, |s| ≤ 1 → F y r ≤ F y s) → deriv (fun s => B s r) y < 0) :
    0 ≤ F t z := by
  by_contra! hn
  have pt := hx.trans_le ht
  let e := -F t z/(2*t)
  have pe : 0 < e := by unfold e; exact div_pos (neg_pos.mpr hn) (by positivity)
  have nC : 0 ≤ C := by linarith [low t ht z hz]
  let T := t+C/e
  have tt : t ≤ T := le_add_of_nonneg_right (div_nonneg nC pe.le)
  let g := fun q : ℝ × ℝ => F q.1 q.2 + e*q.1
  let W := Set.Icc x T ×ˢ Set.Icc (-1:ℝ) 1
  have hW : (t,z) ∈ W := ⟨⟨ht,tt⟩,abs_le.mp hz⟩
  have cg : ContinuousOn g W := (hc.mono (fun _ h => ⟨h.1.1,h.2⟩)).add
    (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨⟨y,r⟩,⟨⟨xy,yT⟩,hr⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (show W.Nonempty from ⟨_,hW⟩) cg
  change x ≤ y at xy
  change y ≤ T at yT
  have pr := hx.trans_le xy
  have hr' : |r| ≤ 1 := abs_le.mpr hr
  have ng : F y r + e*y < 0 := by
    apply lt_of_le_of_lt (hm hW)
    change F t z + e*t < 0
    unfold e; field_simp; linarith
  have nf : F y r < 0 := by linarith [mul_pos pe pr]
  have a : x < y := xy.lt_of_ne (by intro e; rw [←e] at nf; exact nf.not_ge (start r hr'))
  have b : y < T := by
    refine yT.lt_of_ne fun eq => ?_
    have h : e*y=e*t+C := by rw [eq]; unfold T; field_simp
    linarith [low y xy r hr',mul_pos pe pt]
  have mn (s : ℝ) (hs : |s| ≤ 1) : F y r ≤ F y s :=
    le_of_add_le_add_right (show F y r + e*y ≤ F y s + e*y from
      hm (show (y,s) ∈ W from ⟨⟨xy,yT⟩,abs_le.mp hs⟩))
  let G (s) := F s r + e*s
  have lm : IsLocalMin G y := by
    filter_upwards [Ioo_mem_nhds a b] with s hs
    exact hm (show (s,r) ∈ W from ⟨⟨hs.1.le,hs.2.le⟩,hr⟩)
  have dG (s) (hs : x < s) : HasDerivAt G (B s r + e) s := by
    have de : HasDerivAt (fun v => e*v) e s := by simpa using (hasDerivAt_id' s).const_mul e
    exact (d s hs r hr').add de
  have eq : deriv G =ᶠ[𝓝 y] (fun u => B u r + e) := by
    filter_upwards [lt_mem_nhds a] with s hs using (dG s hs).deriv
  have h := RadialTest.second lm (dG y a).continuousAt
  rw [eq.deriv_eq,deriv_add_const] at h
  exact (second y a r hr' nf mn).not_ge h
end MixedPropagation

open Finset in
theorem op4040_decaying_angular_transport (d m : ℕ) (hd : 2 ≤ d)
    (V W : ℕ → ℝ → ℝ) (Q : ℝ → ℝ)
    (hq : ∀ t : ℝ, 0 < t → 0 < Q t)
    (hv : ∀ k ≤ m, ∀ t : ℝ, 0 < t → 0 < V k t)
    (ha : ∀ k ≤ m, ∀ s t : ℝ, 0 < s → s ≤ t → V k t ≤ V k s)
    (dv : ∀ k ≤ m, ∀ t : ℝ, 0 < t → HasDerivAt (V k) (W k t) t)
    (dw : ∀ k ≤ m, ∀ t : ℝ, 0 < t →
      HasDerivAt (W k) (((k:ℝ)*(k+d-2)+Q t)*V k t) t)
    (f : ℕ → ℝ) (hf : ∀ z : ℝ, |z| ≤ 1 →
      0 ≤ ∑ k ∈ range (m+1), f k * spherical_zonal_term d k z)
    (x t : ℝ) (hx : 0 < x) (ht : x ≤ t) (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ ∑ k ∈ range (m+1), f k * (V k t/V k x) * spherical_zonal_term d k z := by
  let Z := spherical_zonal_term d
  let c (k) (u) := f k*(V k u/V k x)
  let F (u r : ℝ) := ∑ k ∈ range (m+1), c k u * Z k r
  let B (u r : ℝ) := ∑ k ∈ range (m+1), f k * (W k u/V k x) * Z k r
  have cz (k) : Continuous (Z k) := by
    unfold Z spherical_zonal_term
    exact ((Polynomial.continuous _).comp (show Continuous (fun z : ℝ => (1+z)/2) by fun_prop)).div_const _
  let G (r : ℝ) := ∑ k ∈ range (m+1), |f k * Z k r|
  have cg : Continuous G := continuous_finsetSum _ fun k _ => (continuous_const.mul (cz k)).abs
  obtain ⟨z₀,_,hG⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_isMaxOn
    (show (Set.Icc (-1:ℝ) 1).Nonempty from ⟨0,by constructor <;> norm_num⟩) cg.continuousOn
  have lem (k) (hk : k ∈ range (m+1)) : k ≤ m := Nat.le_of_lt_succ (mem_range.mp hk)
  refine MixedPropagation.minimum x t hx ht z hz F B ?_ (G z₀) ?_ ?_ ?_ ?_
  · refine continuousOn_finsetSum _ (fun k hk => ?_)
    intro q h
    have hq' : 0 < q.1 := hx.trans_le h.1
    exact ((continuousAt_const.mul (((dv k (lem k hk) q.1 hq').continuousAt.comp
      (continuous_fst.continuousAt)).div_const _)).mul
      ((cz k).continuousAt.comp continuous_snd.continuousAt)).continuousWithinAt
  · intro y hy r hr
    apply neg_le.mp
    refine le_trans ?_ (hG (show r ∈ Set.Icc (-1:ℝ) 1 from abs_le.mp hr))
    unfold F G
    rw [←sum_neg_distrib]
    refine sum_le_sum fun k hk => ?_
    have h0 := hv k (lem k hk) x hx
    have h1 := hv k (lem k hk) y (hx.trans_le hy)
    have h2 : V k y/V k x ≤ 1 := (div_le_one h0).mpr (ha k (lem k hk) x y hx hy)
    rw [show -(c k y * Z k r) = -(f k*Z k r)*(V k y/V k x) by unfold c;ring]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (div_pos h1 h0).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) h2)
  · intro r hr
    refine le_trans (hf r hr) (le_of_eq (sum_congr rfl fun k hk => ?_))
    simp only [c,Z,div_self (hv k (lem k hk) x hx).ne',mul_one]
  · intro y hy r _
    exact HasDerivAt.fun_sum (u := range (m+1)) fun k hk =>
      (((dv k (lem k hk) y (hx.trans hy)).div_const _).const_mul _).mul_const _
  · intro y hy r hr neg mn
    have a := MixedPropagation.angular d m hd (fun k => c k y) r hr mn
    have e : HasDerivAt (fun s => B s r)
        ((∑ k ∈ range (m+1), c k y * ((k:ℝ)*(k+d-2)) * Z k r)+Q y * F y r) y := by
      unfold F
      rw [mul_sum,←sum_add_distrib]
      refine HasDerivAt.fun_sum (u := range (m+1)) fun k hk => ?_
      convert! (((dw k (lem k hk) y (hx.trans hy)).div_const (V k x)).const_mul (f k)).mul_const (Z k r) using 1
      unfold c;ring
    rw [e.deriv]
    exact add_neg_of_nonpos_of_neg a (mul_neg_of_pos_of_neg (hq y (hx.trans hy)) neg)
