import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondCutoffAmplification
import AFTD.Kb.Physics.CvDiamondCriticalThresholdsPositive
import AFTD.Kb.Physics.CvDiamondExponentialToleranceUpper
import AFTD.Kb.Physics.CvDiamondCriticalWindowLower
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G

/-!
# cv_diamond_critical_leading_limits

Topic: quantum_mechanics   Node: ffe8f40d515d

Provenance: original. Related work: Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Put p=(√5−1)/2 and m=4p². As t tends to zero from above, both t times the natural logarithm of 1 / cv_diamond_density_threshold t and t times the natural logarithm of 1 / cv_diamond_quality_threshold t tend to the natural logarithm of m.
-/

namespace DiamondLeak
open Filter Topology Set
lemma lowRate {c : ℝ} (hc : c < Real.log (4*p^2)) :
    ∃ b ∈ Ioo (0:ℝ) (1/1000), c < (1-b)*Real.log (gain b) := by
  have e : gain 0 = 4*p^2 := by unfold gain;ring
  have k : 0 < 4*p^2 := by nlinarith [pBounds.1]
  have h : ContinuousAt (fun b => (1-b)*Real.log (gain b)) 0 :=
    (continuousAt_const.sub continuousAt_id).mul
      ((show ContinuousAt gain 0 by unfold gain;fun_prop).log (by rw [e];exact k.ne'))
  have j := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) h.tendsto
  have hh := j.eventually (lt_mem_nhds (show c < (1-(0:ℝ))*Real.log (gain 0) by simpa [e]))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000))).and hh).exists
lemma highRate {c : ℝ} (hc : Real.log (4*p^2) < c) :
    ∃ b ∈ Ioo (0:ℝ) (1/1000), Real.log (rate b)/(1-42*b) < c := by
  have e : rate 0 = 4*p^2 := by unfold rate;ring
  have k : 0 < 4*p^2 := by nlinarith [pBounds.1]
  have h : ContinuousAt (fun b => Real.log (rate b)/(1-42*b)) 0 :=
    ((show ContinuousAt rate 0 by unfold rate;fun_prop).log (by rw [e];exact k.ne')).div
      (by fun_prop) (by norm_num)
  have j := tendsto_nhdsWithin_of_tendsto_nhds (s:=Ioi (0:ℝ)) h.tendsto
  have hh := j.eventually (gt_mem_nhds (show Real.log (rate 0)/(1-42*0) < c by simpa [e]))
  exact ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/1000))).and hh).exists
end DiamondLeak

namespace DiamondLeak
open Filter Topology Set
lemma asymLower {X : ℝ → ℝ}
    (hx : ∀ t, X t = cv_diamond_density_threshold t ∨ X t = cv_diamond_quality_threshold t)
    (c : ℝ) (hc : c < Real.log (4*p^2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c < t*Real.log (1/X t) := by
  obtain ⟨b,hb,j⟩ := lowRate hc
  have bl := hb.1
  have bu := hb.2
  have k : 0 < b/(1+1/b) := by positivity
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2),
    Ioo_mem_nhdsGT k,cv_diamond_critical_thresholds_positive] with t ht hk hp
  have h := ht.1
  let n := ⌈(1-b)/t⌉₊
  have ha : (1-b)/t ≤ (n:ℝ) := Nat.le_ceil _
  have hb' : b ∈ Ioo (0:ℝ) (1/100) := ⟨bl,by linarith⟩
  have hn : (n:ℝ)+1/b ≤ 1/t := by
    have a : (n:ℝ) < (1-b)/t+1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) h.le)
    have m : 1+1/b ≤ b/t := (le_div_iff₀ h).mpr (by
      rw [mul_comm];exact ((lt_div_iff₀ (by positivity : 0 < 1+1/b)).mp hk.2).le)
    rw [sub_div] at a
    linarith only [m,a]
  obtain ⟨hd,hq⟩ := cv_diamond_exponential_tolerance_upper ht hb' n hn
  have g := gain_gt hb'
  have z : 0 < gain b ^ n := pow_pos (by linarith) _
  have xp : 0 < X t := by rcases hx t with e|e <;> rw [e] <;> tauto
  have xs : X t * gain b ^ n ≤ 1 := by
    rcases hx t with e|e
    · rw [e]; linarith only [(le_div_iff₀ z).mp hd,bu]
    · rw [e]
      have y := (le_div_iff₀ (mul_pos z (by linarith [pBounds.1] : 0 < p))).mp hq
      apply le_of_mul_le_mul_right _ (by linarith [pBounds.1] : 0 < p)
      linarith only [y,bu,pBounds.1]
  have q := Real.log_le_log z (show gain b ^ n ≤ 1 / X t from (le_div_iff₀ xp).mpr ((mul_comm _ _).le.trans xs))
  rw [Real.log_pow] at q
  have r := mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp ha) (Real.log_nonneg g.le)
  linarith only [j,r,mul_le_mul_of_nonneg_left q h.le]

lemma overhead (b : ℝ) (K : ℕ) :
    Tendsto (fun t : ℝ => t*((1+5*(K:ℝ))*Real.log (rate b) - Real.log b + Real.log 10000000000)
      -2*(Real.log t*t)) (𝓝[>] 0) (𝓝 0) := by
  have z : Tendsto (fun t : ℝ => Real.log t*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1)
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (t.mul_const ((1+5*(K:ℝ))*Real.log (rate b) - Real.log b + Real.log 10000000000)).sub
    (z.const_mul 2)
end DiamondLeak

namespace DiamondLeak
open Filter Topology Set
lemma asymUpper {X : ℝ → ℝ}
    (hx : ∀ t, X t = cv_diamond_density_threshold t ∨ X t = cv_diamond_quality_threshold t)
    (c : ℝ) (hc : Real.log (4*p^2) < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), t*Real.log (1/X t) < c := by
  obtain ⟨b,hb,j⟩ := highRate hc
  have bl := hb.1
  have bu := hb.2
  have w : 0 < 1-42*b := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (51/(b/2))
  have overheadBound := (overhead b K).eventually (gt_mem_nhds (sub_pos.mpr j))
  filter_upwards [Ioo_mem_nhdsGT bl,overheadBound] with t ht hk
  have h := ht.1
  let n := ⌈(1/t)/(1-42*b)⌉₊
  have ha : 1/t ≤ (n:ℝ)*(1-42*b) := (div_le_iff₀ w).mp (Nat.le_ceil _)
  have hl := cv_diamond_critical_window_lower (show t ∈ Ioc (0:ℝ) b from ⟨h,ht.2.le⟩) hb n K ha hK.le
  let δ := (b*t^2/10000000000)/rate b^(n+5*K)
  have dp : 0 < δ := hl.1
  have dx : δ ≤ X t := by
    rcases hx t with e|e
    · rw [e]; exact hl.2.1
    · rw [e]; exact hl.2.2
  have xp := dp.trans_le dx
  have lg := Real.log_le_log (one_div_pos.mpr xp) (one_div_le_one_div_of_le dp dx)
  have r := rate_gt bl.le
  have z : 0 < rate b := by linarith
  have eq : Real.log (1/δ) =
      ((n:ℝ)+5*(K:ℝ))*Real.log (rate b) - Real.log b - 2*Real.log t + Real.log 10000000000 := by
    unfold δ
    rw [Real.log_div one_ne_zero dp.ne',Real.log_one,
      Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by norm_num),
      Real.log_mul bl.ne' (by positivity),Real.log_pow,Real.log_pow]
    push_cast
    ring
  rw [eq] at lg
  have hn : (n:ℝ) ≤ (1/t)/(1-42*b)+1 :=
    (Nat.ceil_lt_add_one (by positivity : 0 ≤ (1/t)/(1-42*b))).le
  have bn : t*(n:ℝ) ≤ 1/(1-42*b) + t := by
    refine (mul_le_mul_of_nonneg_left hn h.le).trans_eq ?_
    field_simp
  have ub := mul_le_mul_of_nonneg_right bn (Real.log_nonneg r.le)
  rw [add_mul,one_div,inv_mul_eq_div] at ub
  linarith only [hk,ub,mul_le_mul_of_nonneg_left lg h.le]
end DiamondLeak

open Filter Topology in
theorem cv_diamond_critical_leading_limits :
    let p : ℝ := (Real.sqrt 5 - 1) / 2
    let m : ℝ := 4 * p^2
    Tendsto (fun t : ℝ => t * Real.log (1 / cv_diamond_density_threshold t))
      (𝓝[>] 0) (𝓝 (Real.log m)) ∧
    Tendsto (fun t : ℝ => t * Real.log (1 / cv_diamond_quality_threshold t))
      (𝓝[>] 0) (𝓝 (Real.log m)) := by
  have k (X : ℝ → ℝ)
      (h : ∀ t, X t = cv_diamond_density_threshold t ∨ X t = cv_diamond_quality_threshold t) :
      Tendsto (fun t : ℝ => t * Real.log (1 / X t)) (𝓝[>] 0) (𝓝 (Real.log (4*DiamondLeak.p^2))) :=
    tendsto_order.mpr ⟨DiamondLeak.asymLower h,DiamondLeak.asymUpper h⟩
  exact ⟨k _ (fun _ => Or.inl rfl),k _ (fun _ => Or.inr rfl)⟩
