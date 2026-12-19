import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondHighComponent
import AFTD.Kb.Physics.CvDiamondTailEscape
import AFTD.Kb.Physics.CvDiamondExponentialToleranceUpper
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Physics.CvDiamondTruncatedMoments
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.C

/-!
# cv_diamond_critical_window_lower

Topic: quantum_mechanics   Node: 103a578f046a

Provenance: original. Related work: Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

Let p=(√5−1)/2. Suppose 0<t≤b<1/1000 and N,K are natural numbers with 1/t≤N(1−42b) and 51/(b/2)≤K. Then δ=(bt²/10000000000)/(4p²+6b)^(N+5K) is positive and bounded above by both cv_diamond_density_threshold t and cv_diamond_quality_threshold t.
-/

namespace DiamondLeak
open MeasureTheory Set
lemma recovered {μ : Measure ℝ} (h : good μ) {e d : ℝ} (he : e ≤ d/100000) (hd : 0 < d)
    (domi : dom μ p (1-e)) : 6179/10000 ≤ mass μ (1-d) := by
  letI := h.1
  have k := domi 1 (d-1) zero_le_one
  have m : (∫ x, ramp 1 (d-1) x ∂μ) ≤ mass μ (1-d)*d := by
    have hi := (integrable_const (μ:=μ) d).indicator (measurableSet_Icc (a:=1-d) (b:=1))
    have g := integral_mono_ae (ir h 1 (d-1)) hi (by
      filter_upwards [h.2] with x hx
      by_cases y : x ∈ Icc (1-d) 1
      · rw [indicator_of_mem y]
        exact max_le hd.le (by linarith [hx.2])
      · rw [indicator_of_notMem y]
        have : x < 1-d := lt_of_not_ge fun z => y ⟨z,hx.2⟩
        exact max_le le_rfl (by linarith))
    rw [integral_indicator_const d measurableSet_Icc] at g
    exact g
  apply le_of_mul_le_mul_right _ hd
  have hp : 0 < p := by linarith [pBounds.1]
  nlinarith only [k.trans m,mul_le_mul_of_nonneg_left he hp.le,
    mul_le_mul_of_nonneg_right pBounds.1.le hd.le,hd]
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def rate (b : ℝ) := 4*p^2+6*b
lemma rate_gt {b : ℝ} (hb : 0 ≤ b) : 1 < rate b := by
  unfold rate; nlinarith [pBounds.1]
lemma protect {t b δ : ℝ} (ht : t ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/1000))
    (J : ℕ) (hδ : 0 ≤ δ) (hd : rate b ^ J * δ ≤ b*t^2/10000000000)
    (μ : ℕ → Measure ℝ) (hg : ∀ n, good (μ n)) (hs : ∀ n, μ (n+1) = step (μ n))
    (domi : dom (μ 0) p (1-2*δ)) (n : ℕ) (hn : n ≤ J) :
    6179/10000 ≤ mass (μ n) (1-b*t^2/10000) := by
  have u := ht.1
  have v := ht.2
  have l := hb.1
  have c := hb.2
  have r := (rate_gt l.le).le
  have a (j : ℕ) (hj : j ≤ J) : rate b ^ j * (2*δ) ≤ b*t^2/1000000000 := by
    have m := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r hj) hδ).trans hd
    linarith only [m,mul_nonneg l.le (sq_nonneg t)]
  have rb : 0 < rate b := by linarith
  have aux (j : ℕ) (hj : j ≤ J) : dom (μ j) p (1-rate b ^ j * (2*δ)) := by
    induction j with
    | zero => simpa using domi
    | succ j ih =>
      rw [hs,pow_succ',mul_assoc]
      apply cv_diamond_high_component (hg j) _ ⟨l,by linarith⟩ (ih (by omega))
      exact ⟨by positivity,(a j (by omega)).trans (by
        nlinarith [mul_le_of_le_one_right l.le (show t^2 ≤ 1 by nlinarith)])⟩
  exact recovered (hg n) (by linarith only [a n hn]) (by positivity) (aux n hn)

lemma atomStart {t x r δ : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc t 1)
    (hr : r ∈ Icc (0:ℝ) p) (hh : p*(1-2*δ) ≤ r*x) :
    dom (atoms t x r) p (1-2*δ) ∧ mass (atoms t x r) t = 1 := by
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,by linarith [hr.2,pBounds.2]⟩
  constructor
  · intro a b ha
    change _ ≤ avg (atoms t x r) (ramp a b)
    rw [evalAtoms hr']
    have a1 : a*x+b ≤ ramp a b x := le_max_right _ _
    have a2 : b ≤ ramp a b t := le_trans (by nlinarith [ht.1] : b ≤ a*t+b) (le_max_right _ _)
    have a3 : 0 ≤ ramp a b t := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left a1 hr.1,
      mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr hr.2),
      mul_nonneg (show 0 ≤ 1-p by linarith [pBounds.2]) a3,mul_le_mul_of_nonneg_left hh ha]
  · unfold mass atoms
    simp only [measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem hx,Measure.dirac_apply_of_mem (show t ∈ Icc t 1 from ⟨le_rfl,ht.2⟩),mul_one]
    rw [← ENNReal.ofReal_add hr'.1 (sub_nonneg.mpr hr'.2),add_sub_cancel,ENNReal.ofReal_one,ENNReal.toReal_one]

lemma atomTravel {t b x r δ : ℝ} (ht : t ∈ Ioc (0:ℝ) b) (hb : b ∈ Ioo (0:ℝ) (1/1000)) (N K : ℕ)
    (hN : 1/t ≤ (N:ℝ)*(1-42*b)) (hK : 51/(b/2) ≤ (K:ℝ))
    (hδ : 0 ≤ δ) (hd : rate b ^ (N+5*K) * δ ≤ b*t^2/10000000000)
    (hx : x ∈ Icc t 1) (hr : r ∈ Icc (0:ℝ) p) (hh : p*(1-2*δ) ≤ r*x)
    (μ : ℕ → Measure ℝ) (init : μ 0 = atoms t x r) (hs : ∀ n, μ (n+1) = step (μ n)) :
    ∃ j, 17/20 < mean (μ j) := by
  have tt : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,by linarith [ht.2,hb.2]⟩
  have hg (n : ℕ) : good (μ n) := by
    induction n with
    | zero =>
      rw [init]
      exact atomGood tt ⟨tt.1.trans hx.1,hx.2⟩ ⟨hr.1,by linarith [hr.2,pBounds.2]⟩
    | succ n ih => rw [hs]; exact nextGood ih
  have hi := atomStart tt hx hr hh
  rw [← init] at hi
  obtain ⟨j,_,hit⟩ := cv_diamond_tail_escape ht hb N K hN hK μ hg hs
    (protect ht hb _ hδ hd μ hg hs hi.1) hi.2
  exact ⟨j,hit⟩
end
end DiamondLeak

open DiamondLeak in
theorem cv_diamond_critical_window_lower {t b : ℝ} (ht : t ∈ Set.Ioc (0:ℝ) b)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/1000)) (N K : ℕ)
    (hN : 1/t ≤ (N:ℝ)*(1-42*b)) (hK : 51/(b/2) ≤ (K:ℝ)) :
    let p := (Real.sqrt 5 - 1) / 2
    let δ := (b*t^2/10000000000)/(4*p^2+6*b)^(N+5*K)
    0 < δ ∧ δ ≤ cv_diamond_density_threshold t ∧ δ ≤ cv_diamond_quality_threshold t := by
  let δ := (b*t^2/10000000000)/DiamondLeak.rate b^(N+5*K)
  have ht0 := ht.1
  have ht1 := ht.2
  have hb0 := hb.1
  have hb1 := hb.2
  have hp := DiamondLeak.pBounds.1
  have hp' := DiamondLeak.pBounds.2
  have hr := DiamondLeak.rate_gt hb0.le
  have hr' : 0 < DiamondLeak.rate b := by linarith
  have hd : 0 < δ := by unfold δ; positivity
  have lim : DiamondLeak.rate b^(N+5*K)*δ ≤ b*t^2/10000000000 := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : DiamondLeak.rate b^(N+5*K) ≠ 0)]
  have small : δ ≤ 1/1000 := by
    have h := one_le_pow₀ (n:=N+5*K) hr.le
    nlinarith [mul_le_mul_of_nonneg_right h hd.le,mul_le_of_le_one_right hb0.le (show t^2 ≤ 1 by nlinarith)]
  refine ⟨hd,?_,?_⟩
  · unfold cv_diamond_density_threshold
    apply le_csSup
    · refine ⟨p,?_⟩
      rintro x (eq|⟨_,b,_⟩)
      · rw [show x = 0 from eq]; linarith
      · exact b
    refine Or.inr ⟨hd.le,show δ ≤ p by linarith,?_⟩
    exact atomTravel ht hb N K hN hK hd.le lim
      (show (1:ℝ) ∈ Set.Icc t 1 from ⟨by linarith,le_rfl⟩)
      (show p-δ ∈ Set.Icc (0:ℝ) p from ⟨by linarith,by linarith⟩) (by nlinarith)
      (cv_diamond_density_threshold.iterate t p δ)
      (by rw [cv_diamond_density_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_density_threshold.iterate];rfl)
  · unfold cv_diamond_quality_threshold
    apply le_csSup
    · refine ⟨1-t,?_⟩
      rintro x (eq|⟨_,b,_⟩)
      · rw [show x = 0 from eq]; linarith
      · exact b
    refine Or.inr ⟨hd.le,show δ ≤ 1-t by linarith,?_⟩
    exact atomTravel ht hb N K hN hK hd.le lim
      (show 1-δ ∈ Set.Icc t 1 from ⟨by linarith,by linarith⟩)
      (show p ∈ Set.Icc (0:ℝ) p from ⟨by linarith,by linarith⟩) (by nlinarith)
      (cv_diamond_quality_threshold.iterate t p δ)
      (by rw [cv_diamond_quality_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_quality_threshold.iterate];rfl)
