import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondTruncatedMoments
import AFTD.Kb.Physics.CvDiamondCutoffAmplification
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondNearPerfectMass

/-!
# cv_diamond_exponential_tolerance_upper

Topic: quantum_mechanics   Node: 0f14023816ee

Provenance: original. Related work: Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

For 0<t<1/2, 0<b<1/100 and a natural N satisfying N+1/b≤1/t, set p=(√5−1)/2 and c=(2p−b)(2p−2b). Then cv_diamond_density_threshold t ≤ b/c^N and cv_diamond_quality_threshold t ≤ b/(c^N p).
-/

namespace DiamondLeak
open MeasureTheory Set
lemma evalAtoms {t x r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    avg (atoms t x r) f = r*f x + (1-r)*f t := by
  have integ (y a : ℝ) : Integrable f (ENNReal.ofReal a • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold avg atoms
  rw [integral_add_measure (integ ..) (integ ..),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal hr.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)]
  rfl

lemma boundedAtoms {t x r b : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Ioo (0:ℝ) (1/100)) (N : ℕ) (hN : (N:ℝ)+1/b ≤ 1/t)
    (hx : x ∈ Icc t 1) (hr : r ∈ Icc (0:ℝ) p)
    (μ : ℕ → Measure ℝ) (init : μ 0 = atoms t x r) (hs : ∀ n, μ (n+1) = step (μ n))
    (hit : ∃ j, 17/20 < mean (μ j)) :
    gain b ^ N * (p-r*x) ≤ b := by
  have hr' : r ∈ Icc (0:ℝ) 1 := ⟨hr.1,by linarith [pBounds.2,hr.2]⟩
  have hg : good (μ 0) := by
    rw [init]
    exact atomGood ⟨ht.1.le,by linarith [ht.2]⟩ ⟨ht.1.le.trans hx.1,hx.2⟩ hr'
  have a : avg (μ 0) (flag t) ≤ p ∧ avg (μ 0) (score t) ≤ r*x := by
    rw [init,evalAtoms hr',evalAtoms hr']
    by_cases hh : t < x
    · simp [flag,score,hh,hr.2]
    · simp [flag,score,hh,mul_nonneg hr.1 (ht.1.le.trans hx.1),show 0 ≤ p by linarith [pBounds.1]]
  refine le_trans ?_ (cv_diamond_cutoff_amplification hg hs hit ht.1 hb a.1 N hN)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left a.2 p)
    (pow_nonneg (by linarith [gain_gt hb]) _)
end DiamondLeak

open DiamondLeak in
theorem cv_diamond_exponential_tolerance_upper {t b : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) (1/2))
    (hb : b ∈ Set.Ioo (0:ℝ) (1/100)) (N : ℕ) (hN : (N:ℝ)+1/b ≤ 1/t) :
    let p := (Real.sqrt 5 - 1) / 2
    let c := (2*p-b)*(2*p-2*b)
    cv_diamond_density_threshold t ≤ b / c^N ∧
    cv_diamond_quality_threshold t ≤ b / (c^N * p) := by
  have h1 := hb.1
  have h2 : 0 < DiamondLeak.gain b := by linarith [DiamondLeak.gain_gt hb]
  have hp : 0 < p := by linarith [DiamondLeak.pBounds.1]
  change cv_diamond_density_threshold t ≤ b / DiamondLeak.gain b^N ∧
    cv_diamond_quality_threshold t ≤ b / (DiamondLeak.gain b^N * p)
  constructor
  · unfold cv_diamond_density_threshold
    refine csSup_le ?_ ?_
    · exact ⟨0,Or.inl rfl⟩
    rintro d (eq|⟨hd,hd',n,hit⟩)
    · rw [show d = 0 from eq]; positivity
    change d ≤ p at hd'
    have h := boundedAtoms ht hb N hN
      (show (1:ℝ) ∈ Set.Icc t 1 from ⟨by linarith [ht.2],le_rfl⟩)
      (show p-d ∈ Set.Icc (0:ℝ) p from ⟨by linarith,by linarith⟩)
      (cv_diamond_density_threshold.iterate t p d)
      (by rw [cv_diamond_density_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_density_threshold.iterate];rfl) ⟨n,hit⟩
    apply (le_div_iff₀ (by positivity : 0 < DiamondLeak.gain b^N)).mpr
    linarith only [h]
  · unfold cv_diamond_quality_threshold
    refine csSup_le ?_ ?_
    · exact ⟨0,Or.inl rfl⟩
    rintro e (eq|⟨he,he',n,hit⟩)
    · rw [show e = 0 from eq]; positivity
    have h := boundedAtoms ht hb N hN
      (show 1-e ∈ Set.Icc t 1 from ⟨by linarith,by linarith⟩)
      (show p ∈ Set.Icc (0:ℝ) p from ⟨hp.le,le_rfl⟩)
      (cv_diamond_quality_threshold.iterate t p e)
      (by rw [cv_diamond_quality_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_quality_threshold.iterate];rfl) ⟨n,hit⟩
    apply (le_div_iff₀ (by positivity : 0 < DiamondLeak.gain b^N*p)).mpr
    linarith only [h]
