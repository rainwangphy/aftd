import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkRootedSpliceGain
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.HittingSpliceMixedCubicLimit
import AFTD.Kb.Tcs.HittingSpliceBalancedMixedQuadraticLimit
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.HittingSplicePathPairGain

/-!
# simple_walk_rooted_splice_asymptotic_profile

Topic: graphs   Node: 5c58d6b37cbf

Provenance: original. Related work: AFTD original strengthening of OP-2995 (posed by AFTD for cliques), building on simple_walk_pendant_splice_index_decomposition and Palacios et al., arXiv:2611.34295 §3. Related: The hitting time index under one-vertex identification, doi:10.61091/um129-20.

For any connected simple graph G on Fin p with decidable adjacency, p≥2, and any fixed root r, put m=|E(G)| and q=p−1. Write D(a,b)=simple_walk_rooted_splice_gain G r a b, the rational index of the joined arm minus the index of the two separate arms. For every real x with 0<x≤1/2, as the natural t tends to infinity, take a=floor(x t). The real ratio D(a,t−a)/t³ tends to [2q x(4x²−6x+3)+m x²(4x−3)]/3. In addition, as the natural k tends to infinity with t=2k, [D(k,k)−(4q−m)t³/12]/t² tends to [m(m−1)−q(2m+1)]/4 + sum over all core vertices v of [H_G(r,v)+H_G(v,r)]/m. Here H_G is simple_walk_mean_hit on the original core. All divisions and limits in these formulas are real.
-/

open Finset Filter
open scoped Topology
namespace SplicePathLimits
open SpliceLine SpliceLimits
theorem baseline_form (m t a : ℕ) :
    baseline m t a = 2*(m:ℚ)*((a:ℚ)*(a+1)*(2*a+1)/3 - t*(a*(a+1)/2)) := by
  unfold baseline
  have hrow (i : ℕ) : ((i:ℚ)+1)*(2*((i:ℚ)+1)-t) =
      2*((i:ℚ)+1)^2-(t:ℚ)*((i:ℚ)+1) := by ring
  simp_rw [hrow]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,(SpliceBalanced.depth_moments a).1,(SpliceBalanced.depth_moments a).2]
  ring

theorem band_bound (m t : ℕ) : band m t ≤ 2*(m:ℚ)^2*((t:ℚ)+1)^2 := by
  unfold band
  have hd (s : ℕ) (hs : s < m) : (if s=0 then 0 else ((m:ℚ)-s)*diagonalWeight (t-s)) ≤
      (m:ℚ)*((t:ℚ)+1)^2 := by
    split_ifs with h
    · positivity
    · let k := (t-s+1)/2
      have hkt : k ≤ t+1 := by dsimp [k]; omega
      have hkN : k ≤ t-s+1 := by dsimp [k]; omega
      have h' : 0 ≤ ((t-s:ℕ):ℚ)+1-k := sub_nonneg.mpr (by exact_mod_cast hkN)
      have hnc : ((t-s:ℕ):ℚ) ≤ t := by exact_mod_cast Nat.sub_le t s
      have h2 : ((t-s:ℕ):ℚ)+1-k ≤ t+1 := by linarith only [hnc,Nat.cast_nonneg k (α := ℚ)]
      have hw : diagonalWeight (t-s) ≤ ((t:ℚ)+1)^2 := by
        change (k:ℚ)*_ ≤ _
        simpa only [sq] using mul_le_mul (show (k:ℚ) ≤ t+1 by exact_mod_cast hkt) h2 h' (by positivity : 0 ≤ (t:ℚ)+1)
      refine (mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr (by exact_mod_cast hs.le))).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg s (α := ℚ)]) (sq_nonneg _)
  have hh := sum_le_sum fun (s : ℕ) (hs : s ∈ range m) => hd s (mem_range.mp hs)
  simp only [sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh]

theorem path_cubic (m : ℕ) (x : ℝ) (hx : 0 < x) (hh : x ≤ 1/2) :
    Tendsto (fun t : ℕ => (hitting_splice_path_pair_gain m t (frac x t):ℝ)/(t:ℝ)^3)
      atTop (𝓝 ((m:ℝ)*x^2*(4*x-3)/3)) := by
  let P (s : ℝ × ℝ) := 2*(m:ℝ)*(s.1*(s.1+s.2)*(2*s.1+s.2)/3-s.1*(s.1+s.2)/2)
  let w (t : ℕ) : ℝ := 1/t
  let u (t : ℕ) : ℝ := (frac x t:ℝ)/t
  have hw : Tendsto w atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hu : Tendsto u atTop (𝓝 x) := frac_limit x hx.le
  have hP : Tendsto (fun t => P (u t,w t)) atTop (𝓝 ((m:ℝ)*x^2*(4*x-3)/3)) := by
    convert poly2 P (by dsimp [P]; fun_prop) hu hw using 2 <;> dsimp [P] <;> ring
  let E (s : ℝ) := 2*(m:ℝ)^2*(1+s)^2*s
  have hE : Tendsto (fun t => E (w t)) atTop (𝓝 0) := by
    have h : Continuous E := by dsimp [E]; fun_prop
    simpa [E,Function.comp_def] using (h.tendsto 0).comp hw
  refine close hP hE ?_
  filter_upwards [eventually_ge_atTop (max m 1)] with t ht
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  let a := frac x t
  have heb := hitting_splice_path_pair_switch_bound m t a (frac_half x hx.le hh _) (by omega)
  have he : |hitting_splice_path_pair_gain m t a-baseline m t a| ≤ 2*(m:ℚ)^2*((t:ℚ)+1)^2 := by
    rw [abs_of_nonneg heb.1]; exact heb.2.1.trans (band_bound m t)
  have hform : P (u t,w t) = (baseline m t a:ℝ)/(t:ℝ)^3 := by
    rw [baseline_form]; dsimp [P,u,w,a]; push_cast; field_simp [hp.ne'] <;> ring
  rw [hform,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^3)]
  have hr : |(hitting_splice_path_pair_gain m t a:ℝ)-(baseline m t a:ℝ)| ≤ 2*(m:ℝ)^2*((t:ℝ)+1)^2 := by exact_mod_cast he
  refine (div_le_div_of_nonneg_right hr (by positivity)).trans_eq ?_
  dsimp [E,w]; field_simp [hp.ne'] <;> ring

theorem balanced_band_polynomial (m k : ℕ) (hm : m ≤ k) :
    band m (2*k) =
      2*∑ s ∈ range m, if s=0 then 0 else ((m:ℚ)-s)*
        ((k:ℚ)-(s/2:ℕ)) * ((k:ℚ)+1-s+(s/2:ℕ)) := by
  unfold band
  congr 1
  apply sum_congr rfl; intro s hs
  have hsk := (le_of_lt (mem_range.mp hs)).trans hm
  split_ifs
  · rfl
  · have hk : ((2*k-s+1)/2) = k-s/2 := by omega
    dsimp [diagonalWeight]
    rw [hk, Nat.cast_sub (by omega : s/2 ≤ k), Nat.cast_sub (by omega : s ≤ 2*k)]
    push_cast; ring

theorem band_limit (m : ℕ) : Tendsto (fun k : ℕ => (band m (2*k):ℝ)/(2*(k:ℝ))^2)
    atTop (𝓝 ((m:ℝ)*(m-1)/4)) := by
  let W (k : ℕ) := 1/(k:ℝ)
  have hw : Tendsto W atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  let P (w : ℝ) := 2*∑ s ∈ range m, if s=0 then (0:ℝ) else ((m:ℝ)-s)*
        (1-(s/2:ℕ)*w)*(1+(1-(s:ℝ)+(s/2:ℕ))*w)/4
  have hp : Continuous P := by
    dsimp only [P]
    apply continuous_const.mul
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hi : i=0 <;> simp only [hi,if_true,if_false] <;> fun_prop
  have h0 : P 0 = (m:ℝ)*(m-1)/4 := by
    have hs (s : ℕ) : (if s=0 then (0:ℝ) else ((m:ℝ)-s)*(1-(s/2:ℕ)*0)*(1+(1-(s:ℝ)+(s/2:ℕ))*0)/4) =
        ((m:ℝ)-s)/4 - (if s=0 then (m:ℝ)/4 else 0) := by split_ifs <;> simp_all
    dsimp only [P]; simp_rw [hs]
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    have hi : (∑ i ∈ range m, (i:ℝ)) = (m:ℝ)*(m-1)/2 := by
      clear hs hp P
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ,ih]; push_cast; ring
    rw [hi]
    cases m with
    | zero => simp
    | succ m =>
      simp only [sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
      ring
  have h := (hp.tendsto 0).comp hw
  rw [h0] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (max m 1)] with k hk
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [balanced_band_polynomial m k (by omega)]
  dsimp [P,W,Function.comp_def]
  push_cast
  rw [mul_div_assoc, sum_div]
  congr 1
  apply sum_congr rfl; intro s hs
  split_ifs <;> push_cast <;> field_simp [hk0] <;> ring

theorem path_balanced (m : ℕ) : Tendsto (fun k : ℕ =>
    ((hitting_splice_path_pair_gain m (2*k) k:ℝ) + (m:ℝ)/12*(2*(k:ℝ))^3)/(2*(k:ℝ))^2)
    atTop (𝓝 ((m:ℝ)*(m-1)/4)) := by
  have h := (band_limit m).add ((tendsto_const_nhds (x := (m:ℝ)/6)).mul
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (max m 1)] with k hk
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have he := (hitting_splice_path_pair_switch_bound m (2*k) k le_rfl (by omega)).2.2 rfl
  change hitting_splice_path_pair_gain m (2*k) k-baseline m (2*k) k = band m (2*k) at he
  have hh := eq_add_of_sub_eq he
  rw [hh,baseline_form]; push_cast; field_simp [h0] <;> ring
end SplicePathLimits

open Finset Filter
open scoped Topology
open SpliceLine SplicePathLimits SpliceLimits

theorem simple_walk_rooted_splice_asymptotic_profile (p : ℕ) (hp : 2 ≤ p)
    (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (hc : G.Connected) (r : Fin p) :
    let m : ℝ := G.edgeFinset.card
    let q : ℝ := (p : ℝ) - 1
    (∀ x : ℝ, 0 < x → x ≤ 1/2 →
      Filter.Tendsto (fun t : ℕ =>
        let a := ⌊x * (t : ℝ)⌋₊
        (simple_walk_rooted_splice_gain G r a (t-a) : ℝ) / (t : ℝ)^3)
        Filter.atTop (nhds ((2*q*x*(4*x^2-6*x+3)+m*x^2*(4*x-3))/3))) ∧
    Filter.Tendsto (fun k : ℕ =>
      let t : ℝ := 2*(k : ℝ)
      ((simple_walk_rooted_splice_gain G r k k : ℝ) - (4*q-m)/12*t^3)/t^2)
      Filter.atTop (nhds ((m*(m-1)-q*(2*m+1))/4 +
        ∑ v : Fin p, ((simple_walk_mean_hit G r v + simple_walk_mean_hit G v r : ℚ) : ℝ) / m)) := by
  classical
  letI : Nontrivial (Fin p) := Fin.nontrivial_iff_two_le.mpr hp
  let H := simple_walk_mean_hit G
  let m := G.edgeFinset.card
  have hm : 0 < m := by
    obtain ⟨v,hv⟩ := hc.preconnected.exists_adj_of_nontrivial r
    exact card_pos.mpr ⟨s(r,v), by simpa using hv⟩
  let J := (univ : Finset (Fin p)).erase r
  let q : ℝ := (p:ℝ)-1
  have hcard : (J.card:ℝ) = q := by
    dsimp [J,q]; rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega)]; norm_num
  let A (v) := (H r v-H v r)/2
  let R (v) := (H r v+H v r)/(2*(m:ℚ))
  let Z (v) (t : ℕ) := A v+(t:ℚ)*R v
  have hd (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
      (simple_walk_rooted_splice_gain G r a b : ℝ) = (hitting_splice_path_pair_gain m (a+b) a:ℝ) +
      ∑ v ∈ J, (mixed m (a+b) a (Z v (a+b)):ℝ) := by
    have hh := simple_walk_rooted_splice_path_position_decomposition G hc r a b ha hb hm
    dsimp only at hh
    have hZ v : (H r v-H v r)/2 + ((a+b:ℕ):ℚ)*(H r v+H v r)/(2*(m:ℚ)) = Z v (a+b) := by
      dsimp [Z,A,R]; ring
    change simple_walk_rooted_splice_gain G r a b = hitting_splice_path_pair_gain m (a+b) a +
      ∑ v ∈ J, mixed m (a+b) a ((H r v-H v r)/2+((a+b:ℕ):ℚ)*(H r v+H v r)/(2*(m:ℚ))) at hh
    simp_rw [hZ] at hh
    exact_mod_cast hh
  constructor
  · intro x hx hhalf
    let a := frac x
    let c := 2*x*(4*x^2-6*x+3)/3
    have hmix (v : Fin p) : Tendsto (fun t : ℕ => (mixed m t (a t) (Z v t):ℝ)/(t:ℝ)^3) atTop (𝓝 c) :=
      hitting_splice_mixed_cubic_limit m (A v) (R v) x hx hhalf
    have hsum := tendsto_finsetSum J (fun v _ => hmix v)
    have hall := (path_cubic m x hx hhalf).add hsum
    simp only [sum_const,nsmul_eq_mul,hcard] at hall
    have hlim : (m:ℝ)*x^2*(4*x-3)/3+q*c =
        (2*q*x*(4*x^2-6*x+3)+m*x^2*(4*x-3))/3 := by dsimp [c]; ring
    rw [hlim] at hall
    refine hall.congr' ?_
    filter_upwards [(tendsto_nat_floor_mul_atTop x hx).eventually_ge_atTop 1] with t ht
    have ha := frac_half x hx.le hhalf t
    change 1 ≤ a t at ht
    have hb : 0 < t-a t := by change 2*a t ≤ t at ha; omega
    have he := hd (a t) (t-a t) ht hb
    rw [Nat.add_sub_of_le (by change 2*a t ≤ t at ha; omega : a t ≤ t)] at he
    change (hitting_splice_path_pair_gain m t (a t):ℝ)/(t:ℝ)^3 + _ = (simple_walk_rooted_splice_gain G r (a t) (t-a t):ℝ)/(t:ℝ)^3
    rw [he,add_div,sum_div]
  · let c v := -(2*(m:ℝ)+1)/4+2*(R v:ℝ)
    have hmix (v : Fin p) : Tendsto (fun k : ℕ =>
        ((mixed m (2*k) k (Z v (2*k)):ℝ)-(2*(k:ℝ))^3/3)/(2*(k:ℝ))^2) atTop (𝓝 (c v)) := by
      simpa [Z,c] using hitting_splice_balanced_mixed_quadratic_limit m (A v) (R v)
    have hsum := tendsto_finsetSum J (fun v _ => hmix v)
    have hall := (path_balanced m).add hsum
    have hz : H r r = 0 := (simple_walk_mean_hit_dirichlet_rec G r hc).1
    have hr (v : Fin p) : 2*(R v:ℝ) = ((H r v+H v r:ℚ):ℝ)/(m:ℝ) := by
      dsimp [R]; push_cast; ring
    let f (v : Fin p) := ((H r v+H v r:ℚ):ℝ)/(m:ℝ)
    have hfr : f r = 0 := by simp [f,hz]
    have hf : ∑ v ∈ J, f v = ∑ v, f v := by simpa only [hfr,add_zero] using sum_erase_add univ f (mem_univ r)
    have he : (∑ v ∈ J, c v) = -q*(2*(m:ℝ)+1)/4 + ∑ v, f v := by
      simp only [c,sum_add_distrib,sum_const,nsmul_eq_mul,hcard,hr]
      change _+∑ v ∈ J, f v = _
      rw [hf]; ring
    rw [he] at hall
    have hlim : (m:ℝ)*(m-1)/4+(-q*(2*m+1)/4+∑ v, f v) =
        (m*(m-1)-q*(2*m+1))/4+∑ v, f v := by ring
    rw [hlim] at hall
    refine hall.congr' ?_
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have he := hd k k hk hk
    rw [← two_mul] at he
    let t : ℝ := 2*(k:ℝ)
    change ((hitting_splice_path_pair_gain m (2*k) k:ℝ)+(m:ℝ)/12*t^3)/t^2 +
      (∑ v ∈ J, ((mixed m (2*k) k (Z v (2*k)):ℝ)-t^3/3)/t^2) =
      ((simple_walk_rooted_splice_gain G r k k:ℝ)-(4*q-m)/12*t^3)/t^2
    rw [he,← sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard]; ring
