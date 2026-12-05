import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.SimpleWalkRootedSplicePathPositionDecomposition
import AFTD.Kb.Tcs.HittingSpliceMixedCubicLimit
import AFTD.Kb.Tcs.G

/-!
# hitting_splice_balanced_mixed_quadratic_limit

Topic: graphs   Node: bf6ecd11812b

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

For balanced arms, subtract t cubed over three from one mixed contribution with affine offset z₀+tR. After division by t squared the limit is minus (2m+1)/4 plus 2R, for arbitrary fixed rational z₀,R.
-/

open Finset
namespace SpliceBalanced
open SpliceLine SpliceGraphCoords

theorem small_sum (n d : ℕ) (U : ℚ) (hu : 0 ≤ U) :
    (∑ i ∈ range n, if i < d then U else 0) ≤ (d:ℚ)*U := by
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hu
  have hcard := card_le_card (show (range n).filter (fun i => i < d) ⊆ range d from
    fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  rw [card_range] at hcard
  exact_mod_cast hcard

theorem depth_moments (n : ℕ) :
    (∑ i ∈ range n, ((i:ℚ)+1)) = (n:ℚ)*(n+1)/2 ∧
    (∑ i ∈ range n, ((i:ℚ)+1)^2) = (n:ℚ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih.1,ih.2]; push_cast; constructor <;> ring

theorem arm_sum (m t s : ℕ) :
    (∑ i ∈ range s, arm m t s i) = (s:ℚ)*(s+1)*(2*s+1)/6 +
      ((m:ℚ)+t-2*s)*((s:ℚ)*(s+1)/2) := by
  have he i : arm m t s i = ((i:ℚ)+1)^2+((m:ℚ)+t-2*s)*((i:ℚ)+1) := by dsimp [arm]; ring
  simp_rw [he]
  rw [sum_add_distrib, ← mul_sum, (depth_moments s).1,(depth_moments s).2]

theorem abs_pos (u : ℚ) : |u| = 2*max u 0-u := by
  rcases le_total u 0 with h|h
  · rw [abs_of_nonpos h,max_eq_right h]; ring
  · rw [abs_of_nonneg h,max_eq_left h]; ring

def signedValue (m : ℕ) (t z : ℚ) := t^3/3-(2*m+1)*t^2/4+2*t*z-(1+3*m)*t/3

theorem mixed_error_eq (m k : ℕ) (z : ℚ) :
    mixed m (2*k) k z - signedValue m (2*(k:ℚ)) z =
      2*(∑ i ∈ range (2*k), max (arm m (2*k) (2*k) i-z) 0) -
      4*(∑ i ∈ range k, max (z-arm m (2*k) k i) 0) := by
  have hm := mixed_coords m k k z
  rw [← two_mul] at hm
  rw [hm]
  have hnew i : |z-arm m (2*k) (2*k) i| =
      2*max (arm m (2*k) (2*k) i-z) 0 - arm m (2*k) (2*k) i + z := by
    rw [abs_sub_comm,abs_pos]; ring
  have hold i : |z-arm m (2*k) k i| =
      2*max (z-arm m (2*k) k i) 0 + arm m (2*k) k i - z := by rw [abs_pos]; ring
  unfold row
  simp_rw [hnew,hold]
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_range,arm_sum]
  dsimp [signedValue]; push_cast; ring

theorem new_pos_bound (m t d : ℕ) (z U : ℚ) (hU : |z|+(m:ℚ)*t ≤ U) (hd : U ≤ (d:ℚ)^2) :
    (∑ i ∈ range t, max (arm m t t i-z) 0) ≤ 2*(d:ℚ)*U := by
  have h0 : 0 ≤ U := (add_nonneg (abs_nonneg _) (by positivity)).trans hU
  let w i := if i < d then U else 0
  have hrow (i : ℕ) (hi : i < t) : max (arm m t t i-z) 0 ≤ w i + w (t-1-i) := by
    have hq : arm m t t i = (m:ℚ)*(i+1) - ((i:ℚ)+1)*((t:ℚ)-(i+1)) := by unfold arm; ring
    have hit : (i:ℚ)+1 ≤ t := by exact_mod_cast hi
    have hmt : (m:ℚ)*(i+1) ≤ m*t := mul_le_mul_of_nonneg_left hit (Nat.cast_nonneg _)
    have hprod : 0 ≤ ((i:ℚ)+1)*((t:ℚ)-(i+1)) := mul_nonneg (by positivity) (sub_nonneg.mpr hit)
    have hbound : max (arm m t t i-z) 0 ≤ U := by
      rw [max_le_iff,hq]
      exact ⟨by linarith only [hU,hmt,hprod,neg_le_abs z],h0⟩
    by_cases h1 : i < d <;> by_cases h2 : t-1-i < d
    · simpa [w,h1,h2] using hbound.trans (le_add_of_nonneg_right h0)
    · simpa [w,h1,h2] using hbound
    · simpa [w,h1,h2] using hbound
    · have hdi : (d:ℚ) ≤ i+1 := by exact_mod_cast (show d ≤ i+1 by omega)
      have hdt : (d:ℚ) ≤ (t:ℚ)-(i+1) := by
        have h : d+i+1 ≤ t := by omega
        linarith only [show (d:ℚ)+i+1 ≤ t by exact_mod_cast h]
      have hdd := mul_le_mul hdi hdt (Nat.cast_nonneg d (α := ℚ)) (by positivity : 0 ≤ (i:ℚ)+1)
      simp only [w,if_neg h1,if_neg h2,add_zero,max_le_iff,hq]
      exact ⟨by nlinarith only [hdd,hU,hd,hmt,neg_le_abs z],le_rfl⟩
  calc _ ≤ ∑ i ∈ range t, (w i + w (t-1-i)) := sum_le_sum fun i hi => hrow i (mem_range.mp hi)
       _ = 2 * ∑ i ∈ range t, w i := by rw [sum_add_distrib,sum_range_reflect]; ring
       _ ≤ _ := by linarith only [small_sum t d U h0]

theorem old_pos_bound (m k d : ℕ) (z U : ℚ) (hU : |z| ≤ U) (hd : U ≤ (d:ℚ)^2) :
    (∑ i ∈ range k, max (z-arm m (2*k) k i) 0) ≤ (d:ℚ)*U := by
  refine le_trans (sum_le_sum (g := fun i => if i < d then U else 0) ?_) (small_sum k d U ((abs_nonneg _).trans hU))
  intro i hi
  have hq : arm m (2*k) k i = ((i:ℚ)+1)^2+(m:ℚ)*((i:ℚ)+1) := by unfold arm; push_cast; ring
  have hmq : 0 ≤ (m:ℚ)*((i:ℚ)+1) := by positivity
  rw [hq]
  by_cases hi' : i < d
  · rw [if_pos hi',max_le_iff]; exact ⟨by nlinarith only [le_abs_self z,hU,hmq,sq_nonneg ((i:ℚ)+1)],(abs_nonneg z).trans hU⟩
  · have hd' : (d:ℚ) ≤ i+1 := by exact_mod_cast (show d ≤ i+1 by omega)
    have hsq : (d:ℚ)^2 ≤ ((i:ℚ)+1)^2 := by gcongr
    rw [if_neg hi',max_le_iff]
    exact ⟨by linarith only [le_abs_self z,hU,hd,hsq,hmq],le_rfl⟩

theorem mixed_bound (m k d : ℕ) (z U : ℚ) (hU : |z|+(m:ℚ)*(2*k) ≤ U) (hd : U ≤ (d:ℚ)^2) :
    |mixed m (2*k) k z - signedValue m (2*(k:ℚ)) z| ≤ 4*(d:ℚ)*U := by
  rw [mixed_error_eq,abs_le]
  have hm := new_pos_bound m (2*k) d z U (by simpa using hU) hd
  have ho := old_pos_bound m k d z U (by linarith only [hU,show (0:ℚ) ≤ m*(2*(k:ℚ)) by positivity]) hd
  have hp (s : ℕ) (f : ℕ → ℚ) : 0 ≤ ∑ i ∈ range s, max (f i) 0 := sum_nonneg (fun i _ => le_max_right _ _)
  constructor <;> linarith only [hm,ho,hp (2*k) (fun i => arm m (2*k) (2*k) i-z),hp k (fun i => z-arm m (2*k) k i)]
end SpliceBalanced

open Filter Finset
open scoped Topology
open SpliceLine SpliceBalanced SpliceLimits

theorem hitting_splice_balanced_mixed_quadratic_limit (m : ℕ) (z₀ R : ℚ) :
    Filter.Tendsto (fun k : ℕ =>
      let t := 2*k
      ((SpliceLine.mixed m t k (z₀+(t:ℚ)*R) : ℝ) - (t:ℝ)^3/3)/(t:ℝ)^2)
      Filter.atTop (nhds (-(2*(m:ℝ)+1)/4 + 2*(R:ℝ))) := by
  obtain ⟨N,hN⟩ := affine_bound m z₀ R
  let d (k : ℕ) := Nat.sqrt (N*(2*k+1))+1
  let w (k : ℕ) := 1/(2*(k:ℝ))
  let g (k : ℕ) : ℝ := d k*w k
  have hw : Tendsto w atTop (𝓝 0) := by
    have he (k : ℕ) : w k = (1/2:ℝ)*(1/(k:ℝ)) := by dsimp [w]; ring
    change Tendsto (fun k => w k) _ _
    simp_rw [he]
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1/2:ℝ))).mul
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have gs : Tendsto (fun k => (g k)^2) atTop (𝓝 0) := by
    let B (s : ℝ) := 2*N*s+(2*N+2)*s^2
    have hb : Tendsto (fun k => B (w k)) atTop (𝓝 0) := by
      have h : Continuous B := by dsimp [B]; fun_prop
      simpa [B,Function.comp_def] using (h.tendsto 0).comp hw
    refine squeeze_zero' (.of_forall fun k => sq_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
    have hp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hs := Nat.sqrt_le' (N*(2*k+1))
    have hs' : (Nat.sqrt (N*(2*k+1)):ℝ)^2 ≤ (N:ℝ)*(2*k+1) := by exact_mod_cast hs
    have hcast : (d k:ℝ)^2 ≤ 2*((N:ℝ)*(2*k+1))+2 := by
      dsimp [d]; push_cast
      nlinarith only [hs',sq_nonneg ((Nat.sqrt (N*(2*k+1)):ℝ)-1)]
    calc (g k)^2 = (d k:ℝ)^2*(w k)^2 := by dsimp [g]; ring
         _ ≤ (2*((N:ℝ)*(2*k+1))+2)*(w k)^2 := mul_le_mul_of_nonneg_right hcast (sq_nonneg _)
         _ = B (w k) := by dsimp [w,B]; field_simp [hp.ne'] <;> ring
  have hg : Tendsto g atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp gs
    have hpos k : 0 ≤ g k := by dsimp [g,w]; positivity
    simpa only [Function.comp_def,Real.sqrt_sq (hpos _),Real.sqrt_zero] using h
  let L := -(2*(m:ℝ)+1)/4+2*(R:ℝ)
  let B (k : ℕ) := L + (2*(z₀:ℝ)-(1+3*(m:ℝ))/3)*w k
  have hB : Tendsto B atTop (𝓝 L) := by
    simpa [B] using (tendsto_const_nhds (x := L)).add
      ((tendsto_const_nhds (x := (2*(z₀:ℝ)-(1+3*(m:ℝ))/3))).mul hw)
  let E (k : ℕ) := 4*g k*N*(1+w k)
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E] using (((tendsto_const_nhds (x := (4:ℝ))).mul hg).mul
      (tendsto_const_nhds (x := (N:ℝ)))).mul ((tendsto_const_nhds (x := (1:ℝ))).add hw)
  refine close hB hE ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let z := z₀+((2*k:ℕ):ℚ)*R
  have hU := hN (2*k)
  have hd : N*(2*k+1) ≤ d k ^ 2 := le_of_lt (Nat.lt_succ_sqrt' (N*(2*k+1)))
  have hh := mixed_bound m k (d k) z ((N:ℚ)*((2*k:ℕ)+1)) (by simpa [z] using hU) (by exact_mod_cast hd)
  have hr : |(mixed m (2*k) k z:ℝ)-(signedValue m (2*(k:ℚ)) z:ℝ)| ≤
      4*(d k:ℝ)*((N:ℝ)*(2*k+1)) := by exact_mod_cast hh
  have hform : B k = ((signedValue m (2*(k:ℚ)) z:ℝ)-(2*(k:ℝ))^3/3)/(2*(k:ℝ))^2 := by
    dsimp [B,L,w,signedValue,z]; push_cast; field_simp [hk'.ne'] <;> ring
  change |((mixed m (2*k) k z:ℝ)-((2*k:ℕ):ℝ)^3/3)/((2*k:ℕ):ℝ)^2-B k| ≤ E k
  push_cast
  rw [hform,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (sq_nonneg (2*(k:ℝ)))]
  refine (div_le_div_of_nonneg_right hr (sq_nonneg _)).trans_eq ?_
  dsimp [E,g,w]; field_simp [hk'.ne'] <;> ring
