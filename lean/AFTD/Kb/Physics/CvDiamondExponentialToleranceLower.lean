import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Physics.CvDiamondFiniteEscape
import AFTD.Kb.Physics.CvDiamondTwoLevels
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Physics.CvDiamondNearPerfectMass
import AFTD.Kb.Physics.CvParallel

/-!
# cv_diamond_exponential_tolerance_lower

Topic: quantum_mechanics   Node: a407a8b9c9ab

Provenance: original. Related work: Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

For 0<t<1/2 and every natural N≥51/t, put δ=(t²/1000)/2^(5N). Then 0<δ and both cv_diamond_density_threshold t and cv_diamond_quality_threshold t are at least δ.
-/

namespace DiamondLeak
open MeasureTheory Set
lemma startMass {t x r δ : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc t 1)
    (hr : r ∈ Icc (0:ℝ) 1) (hx' : 1-δ ≤ x) (hr' : p-δ ≤ r) :
    p-δ ≤ mass (atoms t x r) (1-δ) ∧ 9/10 ≤ mass (atoms t x r) t := by
  have a (b : ℝ) (hb : b ≤ x) :
      mass (atoms t x r) b = r + (1-r)*(Measure.dirac t).real (Icc b 1) := by
    unfold mass atoms
    simp only [measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul,
      Measure.dirac_apply_of_mem (show x ∈ Icc b 1 from ⟨hb,hx.2⟩),mul_one]
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr.1,ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)]
  rw [a _ hx',a _ hx.1]
  constructor
  · exact hr'.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hr.2) measureReal_nonneg))
  · rw [measureReal_def,Measure.dirac_apply_of_mem (show t ∈ Icc t 1 from ⟨le_rfl,ht.2⟩),
        ENNReal.toReal_one]
    linarith

lemma finiteAtoms {t x r δ : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2)) (N : ℕ)
    (hN : 51/t ≤ (N:ℝ)) (hδ : 0 ≤ δ) (hd : 2^(5*N)*δ ≤ t^2/1000)
    (hx : x ∈ Icc t 1) (hr : r ∈ Icc (0:ℝ) 1) (hx' : 1-δ ≤ x) (hr' : p-δ ≤ r)
    (μ : ℕ → Measure ℝ) (init : μ 0 = atoms t x r) (hs : ∀ n, μ (n+1) = step (μ n)) :
    ∃ j, 17/20 < mean (μ j) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,by linarith [ht.2]⟩
  have hi := startMass ht' hx hr hx' hr'
  rw [← init] at hi
  have hg : good (μ 0) := by
    rw [init]
    exact atomGood ht' ⟨ht.1.le.trans hx.1,hx.2⟩ hr
  obtain ⟨j,_,hit⟩ := cv_diamond_finite_escape ht N hN hδ hd μ hg hs hi.1 hi.2
  exact ⟨j,hit⟩
end DiamondLeak

open DiamondLeak in
theorem cv_diamond_exponential_tolerance_lower {t : ℝ} (ht : t ∈ Set.Ioo (0:ℝ) (1/2))
    (N : ℕ) (hN : 51/t ≤ (N:ℝ)) :
    let δ := (t^2/1000)/2^(5*N)
    0 < δ ∧ δ ≤ cv_diamond_density_threshold t ∧ δ ≤ cv_diamond_quality_threshold t := by
  let δ := (t^2/1000)/2^(5*N)
  have ht0 := ht.1
  have ht1 := ht.2
  have hp := DiamondLeak.pBounds.1
  have hp' := DiamondLeak.pBounds.2
  have hd : 0 < δ := by unfold δ; positivity
  have lim : 2^(5*N)*δ ≤ t^2/1000 := by
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^(5*N) ≠ 0)]
  have small : δ ≤ 1/1000 := by
    have h := one_le_pow₀ (n:=5*N) (by norm_num : (1:ℝ) ≤ 2)
    nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  refine ⟨hd,?_,?_⟩
  · unfold cv_diamond_density_threshold
    apply le_csSup
    · refine ⟨p,?_⟩
      rintro x (eq|⟨_,b,_⟩)
      · rw [show x = 0 from eq]; linarith
      · exact b
    refine Or.inr ⟨hd.le,show δ ≤ p by linarith,?_⟩
    exact finiteAtoms ht N hN hd.le lim
      (show (1:ℝ) ∈ Set.Icc t 1 from ⟨by linarith,le_rfl⟩)
      (show p-δ ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) (by linarith) le_rfl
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
    exact finiteAtoms ht N hN hd.le lim
      (show 1-δ ∈ Set.Icc t 1 from ⟨by linarith,by linarith⟩)
      (show p ∈ Set.Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) le_rfl (by linarith)
      (cv_diamond_quality_threshold.iterate t p δ)
      (by rw [cv_diamond_quality_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_quality_threshold.iterate];rfl)
