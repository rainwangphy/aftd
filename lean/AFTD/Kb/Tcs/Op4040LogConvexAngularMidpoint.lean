import AFTD.Prelude
import AFTD.Kb.Tcs.SphericalZonalTerm
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G

/-!
# op4040_log_convex_angular_midpoint

Topic: combinatorics   Node: 1d391ea00653

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

Let H_k(t) be strictly positive on t>0 for every k. At every minimum z of every linear combination of the zonal terms of degrees 1 through m on the unit interval from minus one to one, suppose the sum of the evaluated terms times log H_k(t) with the same coefficients is convex in t. Then multiplying each nonconstant mode by H_k(x) H_k(y)/H_k((x+y)/2)² for x,y positive preserves nonnegativity of the whole polynomial including any constant.
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace MidpointFlow
open Real Finset Filter Topology

lemma boundary (f : ℝ → ℝ) (c x : ℝ) (hx : 0 < x) (hx' : x ≤ 1)
    (hd : HasDerivAt f c x) (hc : 0 < c)
    (hm : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f x ≤ f t) : False := by
  have h0 := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1.eventually
    (lt_mem_nhds hc)
  have h1 : ∀ᶠ t in 𝓝[<] x, 0 < t := (lt_mem_nhds hx).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t in 𝓝[<] x, t < x := self_mem_nhdsWithin
  obtain ⟨t,ht,hp,hn⟩ := (h0.and (h1.and h2)).exists
  change 0 < slope f x t at ht
  rw [slope_def_field] at ht
  exact ht.not_ge (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hm t hp.le (hn.le.trans hx')))
    (sub_nonpos.mpr hn.le))

lemma flow (s : Finset ℕ) (Z : ℕ → ℝ → ℝ) (hz : ∀ k, Continuous (Z k))
    (l : ℕ → ℝ)
    (gen : ∀ c : ℕ → ℝ, ∀ z : ℝ, |z| ≤ 1 →
      (∀ y : ℝ, |y| ≤ 1 → (∑ k ∈ s, c k * Z k z) ≤ ∑ k ∈ s, c k * Z k y) →
      0 ≤ ∑ k ∈ s, c k * Z k z * l k)
    (f : ℕ → ℝ) (a : ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ a + ∑ k ∈ s, f k * Z k z)
    (z : ℝ) (h : |z| ≤ 1) :
    0 ≤ a + ∑ k ∈ s, f k * exp (l k) * Z k z := by
  by_contra! hn
  let ε := -(a + ∑ k ∈ s, f k * exp (l k) * Z k z)/2
  have hp : 0 < ε := by unfold ε; linarith
  let F (t y : ℝ) := a + (∑ k ∈ s, f k * exp (t*l k) * Z k y) + ε*t
  let W := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1
  have hW : (1,z) ∈ W := ⟨⟨zero_le_one,le_rfl⟩,abs_le.mp h⟩
  have cont : Continuous (fun q : ℝ × ℝ => F q.1 q.2) := by
    refine (continuous_const.add (continuous_finsetSum _ fun k _ => ?_)).add
      (continuous_const.mul continuous_fst)
    exact (continuous_const.mul (Real.continuous_exp.comp
      (continuous_fst.mul continuous_const))).mul ((hz k).comp continuous_snd)
  obtain ⟨⟨t,y⟩,⟨⟨ht,ht'⟩,hy⟩,hm⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMinOn (show W.Nonempty from ⟨_,hW⟩) cont.continuousOn
  change 0 ≤ t at ht
  change t ≤ 1 at ht'
  have hya : |y| ≤ 1 := abs_le.mpr hy
  have lt : F t y < 0 := by
    apply lt_of_le_of_lt (hm hW)
    change F 1 z < 0
    simp only [F,one_mul,mul_one,ε]
    linarith only [hn]
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht ?_
    rintro rfl
    simp only [F,zero_mul,exp_zero,mul_one,mul_zero,add_zero] at lt
    exact lt.not_ge (hf y hya)
  let c := fun k => f k*exp (t*l k)
  have g : 0 ≤ ∑ k ∈ s, c k * Z k y * l k := by
    apply gen c y hya
    intro u hu
    have e : F t y ≤ F t u := hm (show (t,u) ∈ W from ⟨⟨ht,ht'⟩,abs_le.mp hu⟩)
    exact le_of_add_le_add_left (le_of_add_le_add_right e)
  have d (k) : HasDerivAt (fun v => f k*exp (v*l k)*Z k y) (c k*Z k y*l k) t := by
    convert! (((((hasDerivAt_id' t).mul_const (l k)).exp).const_mul (f k)).mul_const (Z k y)) using 1
    unfold c
    ring
  have dd : HasDerivAt (fun v => F v y) ((∑ k ∈ s, c k*Z k y*l k)+ε) t := by
    have de : HasDerivAt (fun v => ε*v) ε t := by simpa using (hasDerivAt_id' t).const_mul ε
    exact ((HasDerivAt.fun_sum (u := s) (fun k _ => d k)).const_add a).add de
  exact boundary _ _ _ ht0 ht' dd (add_pos_of_nonneg_of_pos g hp)
    (fun u hu hu' => hm (show (u,y) ∈ W from ⟨⟨hu,hu'⟩,hy⟩))
end MidpointFlow

open Real Finset in
theorem op4040_log_convex_angular_midpoint (d m : ℕ) (H : ℕ → ℝ → ℝ)
    (hH : ∀ k, ∀ t : ℝ, 0 < t → 0 < H k t)
    (hc : ∀ c : ℕ → ℝ, ∀ z : ℝ, |z| ≤ 1 →
      (∀ y : ℝ, |y| ≤ 1 → (∑ k ∈ Icc 1 m, c k * spherical_zonal_term d k z) ≤
        ∑ k ∈ Icc 1 m, c k * spherical_zonal_term d k y) →
      ConvexOn ℝ (Set.Ioi 0) (fun t => ∑ k ∈ Icc 1 m,
        c k * spherical_zonal_term d k z * log (H k t)))
    (f : ℕ → ℝ) (a : ℝ)
    (hf : ∀ z : ℝ, |z| ≤ 1 → 0 ≤ a + ∑ k ∈ Icc 1 m, f k * spherical_zonal_term d k z)
    (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (z : ℝ) (hz : |z| ≤ 1) :
    0 ≤ a + ∑ k ∈ Icc 1 m, f k * (H k x * H k y / H k ((x+y)/2)^2) * spherical_zonal_term d k z := by
  let l := fun k => log (H k x)+log (H k y)-2*log (H k ((x+y)/2))
  have he (k) : H k x * H k y / H k ((x+y)/2)^2 = exp (l k) := by
    unfold l
    rw [Real.exp_sub,Real.exp_add,Real.exp_log (hH k x hx),Real.exp_log (hH k y hy),
        two_mul,Real.exp_add,Real.exp_log (hH k _ (by positivity)),sq]
  have cont (k : ℕ) : Continuous (spherical_zonal_term d k) := by
    unfold spherical_zonal_term
    exact ((Polynomial.continuous _).comp (show Continuous (fun z : ℝ => (1+z)/2) by fun_prop)).div_const _
  simp_rw [he]
  apply MidpointFlow.flow (Icc 1 m) (spherical_zonal_term d) cont l _ f a hf z hz
  intro c v hv hm
  have h := (hc c v hv hm).2 (show x ∈ Set.Ioi (0:ℝ) from hx)
    (show y ∈ Set.Ioi (0:ℝ) from hy) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show (1:ℝ)/2 * x + 1/2 * y = (x+y)/2 by ring] at h
  simp only [l,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  simp_rw [show ∀ u w : ℝ, u*(2*w)=2*(u*w) from fun _ _ => by ring,←mul_sum]
  linarith only [h]
