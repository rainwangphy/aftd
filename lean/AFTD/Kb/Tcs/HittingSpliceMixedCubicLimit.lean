import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound

/-!
# hitting_splice_mixed_cubic_limit

Topic: graphs   Node: 16709e67173e

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

For any fixed core edge count and affine rational core offset, the mixed contribution at floor(x t) divided by t cubed tends to 2x(4x²−6x+3)/3 for 0<x≤1/2.
-/

open Filter Finset
open scoped Topology
namespace SpliceLimits
theorem close {f g e : ℕ → ℝ} {L : ℝ} (hg : Tendsto g atTop (𝓝 L))
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ᶠ k in atTop, |f k-g k| ≤ e k) :
    Tendsto f atTop (𝓝 L) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k => g k-e k) (h := fun k => g k+e k)
  · simpa using hg.sub he
  · simpa using hg.add he
  · filter_upwards [hb] with k hk; linarith only [(abs_le.mp hk).1]
  · filter_upwards [hb] with k hk; linarith only [(abs_le.mp hk).2]

noncomputable def frac (x : ℝ) (t : ℕ) : ℕ := ⌊x*(t:ℝ)⌋₊
theorem frac_half (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 1/2) (t : ℕ) :
    2*frac x t ≤ t := by
  have hf := Nat.floor_le (mul_nonneg hx (Nat.cast_nonneg t))
  have hm := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg t (α := ℝ))
  change 2*⌊x*(t:ℝ)⌋₊ ≤ t
  exact_mod_cast (show 2*(⌊x*(t:ℝ)⌋₊:ℝ) ≤ t by linarith)
theorem frac_limit (x : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun t : ℕ => (frac x t:ℝ)/(t:ℝ)) atTop (𝓝 x) :=
  (tendsto_nat_floor_mul_div_atTop hx).comp tendsto_natCast_atTop_atTop

theorem poly2 (P : ℝ × ℝ → ℝ) (hP : Continuous P) {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    Tendsto (fun t => P (f t,g t)) atTop (𝓝 (P (x,y))) :=
  (hP.tendsto _).comp (hf.prodMk_nhds hg)

theorem affine_bound (m : ℕ) (z R : ℚ) : ∃ N : ℕ, ∀ t : ℕ,
    |z+(t:ℚ)*R|+(m:ℚ)*t ≤ (N:ℚ)*(t+1) := by
  obtain ⟨N,hN⟩ := exists_nat_ge (|z|+|R|+m)
  refine ⟨N, fun t => ?_⟩
  have ht := abs_add_le z ((t:ℚ)*R)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℚ))] at ht
  have hA : |R|+m ≤ N := by linarith only [hN,abs_nonneg z]
  have hB : |z| ≤ N := by linarith only [hN,abs_nonneg R,Nat.cast_nonneg m (α := ℚ)]
  linarith only [ht,hB,mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg t (α := ℚ))]

end SpliceLimits

open Finset
namespace SpliceMixed
open SpliceLine
theorem second_moment (k : ℕ) :
    (∑ i ∈ range k, (i:ℚ)^2) = (k:ℚ)*(k-1)*(2*k-1)/6 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring
theorem factor (t a i : ℕ) :
    coord 0 t a i = ((i:ℚ)-a)*((i:ℚ)+a-t) := by simp [coord]; ring
def tailPolynomial (t a : ℚ) :=
  a*(a-1)*(2*a-1)/6 - t*(a*(a-1)/2) + a*(a*(t-a))
def barePolynomial (t a : ℚ) :=
  (2*t+1)*a*(t-a) - 4*tailPolynomial t a
theorem bare (t a : ℕ) (ha : 2*a ≤ t) : mixed 0 t a 0 = barePolynomial t a := by
  let f := coord 0 t a
  have hv (i : ℕ) : f i = (i:ℚ)^2-t*i+(a:ℚ)*(t-a) := by dsimp [f,coord]; ring
  have hs (i : ℕ) (hi : i ≤ t) :
      max (f i) 0 = (if i < a then f i else 0)+(if t-i < a then f (t-i) else 0) := by
    have href : f (t-i) = f i := by rw [hv,hv,Nat.cast_sub hi]; ring
    rw [href]
    by_cases hlow : i < a
    · have hr : ¬ t-i < a := by omega
      have h1 : (i:ℚ)-a ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hlow.le)
      have h2 : (i:ℚ)+a-t ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show i+a ≤ t by omega))
      have hp : 0 ≤ f i := by rw [show f i = _ from factor t a i]; exact mul_nonneg_of_nonpos_of_nonpos h1 h2
      simp [hlow,hr,hp]
    · by_cases hhi : t-i < a
      · have h1 : 0 ≤ (i:ℚ)-a := sub_nonneg.mpr (by exact_mod_cast (show a ≤ i by omega))
        have h2 : 0 ≤ (i:ℚ)+a-t := sub_nonneg.mpr (by exact_mod_cast (show t ≤ i+a by omega))
        have hp : 0 ≤ f i := by rw [show f i = _ from factor t a i]; exact mul_nonneg h1 h2
        simp [hlow,hhi,hp]
      · have h1 : 0 ≤ (i:ℚ)-a := sub_nonneg.mpr (by exact_mod_cast (show a ≤ i by omega))
        have h2 : (i:ℚ)+a-t ≤ 0 := sub_nonpos.mpr (by exact_mod_cast (show i+a ≤ t by omega))
        have hn : f i ≤ 0 := by rw [show f i = _ from factor t a i]; exact mul_nonpos_of_nonneg_of_nonpos h1 h2
        simp [hlow,hhi,hn]
  let g i := if i < a then f i else 0
  have hrow (i : ℕ) (hi : i ≤ t) :
      |(0:ℚ)-coord 0 t 0 i| - |(0:ℚ)-coord 0 t a i| =
        (a:ℚ)*(t-a)-2*(g i+g (t-i)) := by
    have hu : coord 0 t 0 i ≤ 0 := by
      rw [factor]; simp only [Nat.cast_zero,add_zero,sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (by exact_mod_cast hi))
    have he : coord 0 t 0 i = f i -(a:ℚ)*(t-a) := by rw [hv,factor]; simp; ring
    have hsplit : |f i| = 2*max (f i) 0-f i := by
      rcases le_total (f i) 0 with h|h
      · rw [abs_of_nonpos h,max_eq_right h]; ring
      · rw [abs_of_nonneg h,max_eq_left h]; ring
    simp only [zero_sub,abs_neg]
    rw [abs_of_nonpos hu,he]
    change -(f i-_) - |f i| = _
    rw [hsplit,hs i hi]; dsimp [g]; ring
  have hpow : (∑ i ∈ range a, f i) = tailPolynomial t a := by
    simp_rw [hv]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,second_moment,sum_id,sum_const,nsmul_eq_mul,card_range]
    rfl
  have hleft : (∑ i ∈ range (t+1), g i) = tailPolynomial t a :=
    (truncate_sum _ _ (by omega : a ≤ t+1) f).trans hpow
  have href : (∑ i ∈ range (t+1), g (t-i)) = ∑ i ∈ range (t+1), g i := by
    simpa using sum_range_reflect g (t+1)
  unfold mixed
  rw [sum_congr rfl fun i hi => hrow i (by have := mem_range.mp hi; omega)]
  rw [sum_sub_distrib,← mul_sum _ _ (2:ℚ),sum_add_distrib,href,hleft,sum_const,nsmul_eq_mul,card_range]
  dsimp only [barePolynomial]; push_cast; ring

theorem abs_diff_ub (u v : ℚ) : |u-v| ≤ |u|+|v| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le u (-v)
theorem abs_diff_bound (u v : ℚ) : |(|u|-|v|)| ≤ |u-v| := abs_abs_sub_abs_le_abs_sub ..
theorem perturb (m t a : ℕ) (ha : a ≤ t) (z : ℚ) :
    |mixed m t a z-mixed 0 t a 0| ≤ (m:ℚ)*t^2+(t+1:ℕ)*(2*|z|+2*m*t) := by
  have hrow (i a' : ℕ) (hi : i ≤ t) (ha' : a' ≤ t) :
      |(|z-coord m t a' i|-|0-coord 0 t a' i|)| ≤ |z|+(m:ℚ)*t := by
    have hdist : |(i:ℚ)-a'| ≤ t := by
      rw [abs_le]; constructor <;> linarith only [show (i:ℚ) ≤ t by exact_mod_cast hi,
        show (a':ℚ) ≤ t by exact_mod_cast ha',Nat.cast_nonneg i (α := ℚ),Nat.cast_nonneg a' (α := ℚ)]
    refine (abs_diff_bound _ _).trans ?_
    have he : (z-coord m t a' i)-(0-coord 0 t a' i) = z-(m:ℚ)*|(i:ℚ)-a'| := by simp [coord]; ring
    rw [he]
    calc |z-(m:ℚ)*(|(i:ℚ)-a'|)| ≤ |z|+|(m:ℚ)*(|(i:ℚ)-a'|)| := abs_diff_ub .. 
      _ ≤ _ := by rw [abs_mul,abs_abs,abs_of_nonneg (Nat.cast_nonneg m : 0 ≤ (m:ℚ))]
                  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdist (Nat.cast_nonneg m))
  let e i := (|z-coord m t 0 i|-|0-coord 0 t 0 i|)-(|z-coord m t a i|-|0-coord 0 t a i|)
  have he (i : ℕ) (hi : i ≤ t) : |e i| ≤ 2*|z|+2*m*t := by
    exact (abs_diff_ub _ _).trans (by linarith only [hrow i 0 hi (Nat.zero_le _), hrow i a hi ha])
  have hd : mixed m t a z - mixed 0 t a 0 =
      (m:ℚ)*a*((t:ℚ)-a) + ∑ i ∈ range (t+1), e i := by
    simp [mixed,e,sum_sub_distrib]; ring
  rw [hd]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast ha)))]
    have ht : (a:ℚ) ≤ t := by exact_mod_cast ha
    have h2 : (a:ℚ) * ((t:ℚ)-a) ≤ t^2 :=
      (mul_le_mul ht (show (t:ℚ)-a ≤ t by linarith only [Nat.cast_nonneg a (α := ℚ)]) (by linarith) (Nat.cast_nonneg _)).trans_eq (sq _).symm
    linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m (α := ℚ))]
  · calc |∑ i ∈ range (t+1), e i| ≤ ∑ i ∈ range (t+1), |e i| := Finset.abs_sum_le_sum_abs ..
         _ ≤ ∑ _i ∈ range (t+1), (2*|z|+2*m*t) := by
           apply sum_le_sum; intro i hi; exact he i (by have := mem_range.mp hi; omega)
         _ = _ := by simp <;> ring
end SpliceMixed

open Filter Finset
open scoped Topology
open SpliceLine SpliceMixed SpliceLimits

theorem hitting_splice_mixed_cubic_limit (m : ℕ) (z₀ R : ℚ) (x : ℝ)
    (hx : 0 < x) (hh : x ≤ 1/2) :
    Filter.Tendsto (fun t : ℕ =>
      (SpliceLine.mixed m t ⌊x*(t:ℝ)⌋₊ (z₀+(t:ℚ)*R) : ℝ)/(t:ℝ)^3)
      Filter.atTop (nhds (2*x*(4*x^2-6*x+3)/3)) := by
  obtain ⟨N,hN⟩ := affine_bound m z₀ R
  let P (s : ℝ × ℝ) :=
    (2+s.2)*s.1*(1-s.1) - 4*(s.1*(s.1-s.2)*(2*s.1-s.2)/6 -
      s.1*(s.1-s.2)/2+s.1^2*(1-s.1))
  let w (t : ℕ) : ℝ := 1/(t:ℝ)
  let u (t : ℕ) : ℝ := (frac x t:ℝ)/(t:ℝ)
  have hw : Tendsto w atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hu : Tendsto u atTop (𝓝 x) := frac_limit x hx.le
  have hP : Tendsto (fun t => P (u t,w t)) atTop (𝓝 (2*x*(4*x^2-6*x+3)/3)) := by
    convert poly2 P (by dsimp [P]; fun_prop) hu hw using 2 <;> dsimp [P] <;> ring
  let E (s : ℝ) := (m:ℝ)*s + 2*N*(1+s)^2*s
  have hE : Tendsto (fun t => E (w t)) atTop (𝓝 0) := by
    have h : Continuous E := by dsimp [E]; fun_prop
    simpa [E,Function.comp_def] using (h.tendsto 0).comp hw
  refine close hP hE ?_
  filter_upwards [eventually_ge_atTop (1:ℕ)] with t ht
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ha := frac_half x hx.le hh t
  let a := frac x t
  let z := z₀+(t:ℚ)*R
  have hb := perturb m t a (by dsimp [a]; omega) z
  have he := hN t
  have hineq : |mixed m t a z - barePolynomial t a| ≤
      (m:ℚ)*t^2+2*N*((t:ℚ)+1)^2 := by
    rw [← bare t a ha]
    refine hb.trans ?_
    push_cast
    have hmul := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*((t:ℚ)+1))
    dsimp [z]; linarith only [hmul]
  have hr : |(mixed m t a z:ℝ)-(barePolynomial t a:ℝ)| ≤ (m:ℝ)*t^2+2*N*((t:ℝ)+1)^2 := by exact_mod_cast hineq
  have hform : P (u t,w t) = (barePolynomial t a : ℝ)/(t:ℝ)^3 := by
    dsimp [P,u,w,a,barePolynomial,tailPolynomial]
    push_cast
    field_simp [hp.ne'] <;> ring
  change |(mixed m t a z:ℝ)/(t:ℝ)^3-P (u t,w t)| ≤ E (w t)
  rw [hform,← sub_div,abs_div,abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^3)]
  refine (div_le_div_of_nonneg_right hr (by positivity)).trans_eq ?_
  dsimp [E,w]; field_simp [hp.ne'] <;> ring
