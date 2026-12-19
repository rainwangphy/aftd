import AFTD.Prelude
import AFTD.Kb.Physics.CvDiamondDensityThreshold
import AFTD.Kb.Physics.CvDiamondQualityThreshold
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich

/-!
# cv_diamond_critical_threshold_upper

Topic: quantum_mechanics   Node: d9bcfac274af

Provenance: helper lemma. Helper for OP-3953 on critical leakage in the random diamond recursion, using the continuous-variable parallel rule from arXiv:2612.01750.

For every real 0<t<1/2, with r=(√5−1)/2, the density threshold lies in [0,(1−r)t/(1−t)] and the quality threshold lies in [0,rt]. Both are defined using the specified independent diamond iterations.
-/

namespace DiamondLeak
open MeasureTheory Filter Topology
noncomputable def atoms (t x r : ℝ) : Measure ℝ :=
  ENNReal.ofReal r • Measure.dirac x + ENNReal.ofReal (1-r) • Measure.dirac t

lemma atomMean {t x r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    mean (atoms t x r) = r*x + (1-r)*t := by
  have integ (y a : ℝ) : Integrable (fun z : ℝ => z) (ENNReal.ofReal a • Measure.dirac y) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  unfold mean atoms
  rw [integral_add_measure (integ ..) (integ ..),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal hr.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hr.2)]
  rfl

lemma atomGood {t x r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) : good (atoms t x r) := by
  constructor
  · constructor
    simp only [atoms,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_add hr.1 (sub_nonneg.mpr hr.2),add_sub_cancel,ENNReal.ofReal_one]
  have atDirac (c y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      ∀ᵐ z ∂(ENNReal.ofReal c • Measure.dirac y), z ∈ Set.Icc (0:ℝ) 1 := by
    have h : ∀ᵐ z ∂(Measure.dirac y), z ∈ Set.Icc (0:ℝ) 1 :=
      (ae_dirac_iff measurableSet_Icc).mpr hy
    rw [ae_iff] at h ⊢
    rw [Measure.smul_apply,h,smul_zero]
  exact ae_add_measure_iff.mpr ⟨atDirac _ _ hx,atDirac _ _ ht⟩

noncomputable def p : ℝ := (Real.sqrt 5 - 1) / 2
lemma golden : p^2+p=1 ∧ 1/2<p ∧ p<17/20 := by
  have k := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have z := Real.sqrt_nonneg 5
  unfold p
  refine ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma barrier {μ : Measure ℝ} (h : good μ) (hx : mean μ ≤ p) : mean (step μ) ≤ p := by
  have lo := (cv_diamond_deficit_sandwich μ h).1
  have sq : (mean μ)^2 ≤ p^2 := pow_le_pow_left₀ (meanBound h).1 hx 2
  have h1 : p ≤ 1-(mean μ)^2 := by linarith only [sq,golden.1]
  have h2 := pow_le_pow_left₀ (show 0 ≤ p by linarith [golden.2.1]) h1 2
  linarith only [lo,h2,golden.1]

lemma necessary {t x r : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hr : r ∈ Set.Icc (0:ℝ) 1) (μ : ℕ → Measure ℝ)
    (h0 : μ 0 = atoms t x r) (hs : ∀ n, μ (n+1) = step (μ n))
    (n : ℕ) (hit : 17/20 < mean (μ n)) : p < r*x+(1-r)*t := by
  by_contra! h
  have aux (k : ℕ) : good (μ k) ∧ mean (μ k) ≤ p := by
    induction k with
    | zero =>
      rw [h0,atomMean hr]
      exact ⟨atomGood ht hx hr,h⟩
    | succ k ih =>
      rw [hs]
      exact ⟨nextGood ih.1,barrier ih.1 ih.2⟩
  exact (not_lt_of_ge ((aux n).2.trans golden.2.2.le)) hit
end DiamondLeak

open DiamondLeak in
theorem cv_diamond_critical_threshold_upper (t : ℝ) (ht : t ∈ Set.Ioo (0:ℝ) (1/2)) :
    let r := (Real.sqrt 5 - 1) / 2
    0 ≤ cv_diamond_density_threshold t ∧ cv_diamond_density_threshold t ≤ (1-r)*t/(1-t) ∧
    0 ≤ cv_diamond_quality_threshold t ∧ cv_diamond_quality_threshold t ≤ r*t := by
  change 0 ≤ cv_diamond_density_threshold t ∧ cv_diamond_density_threshold t ≤ (1-DiamondLeak.p)*t/(1-t) ∧
    0 ≤ cv_diamond_quality_threshold t ∧ cv_diamond_quality_threshold t ≤ DiamondLeak.p*t
  have h1 : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,by linarith [ht.2]⟩
  have h2 : DiamondLeak.p ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [DiamondLeak.golden.2.1],by linarith [DiamondLeak.golden.2.2]⟩
  have h3 : 0 < 1-t := by linarith [ht.2]
  have roll (S : Set ℝ) (a : ℝ) (ha : 0 ≤ a) (h : ∀ x ∈ S, x ≤ a) :
      0 ≤ sSup ({0} ∪ S) ∧ sSup ({0} ∪ S) ≤ a := by
    have hm : (0:ℝ) ∈ ({0} ∪ S) := Or.inl rfl
    have hu (x) (hx : x ∈ ({0} ∪ S)) : x ≤ a := by
      rcases hx with (e|e)
      · exact (show x = 0 from e).symm ▸ ha
      · exact h x e
    exact ⟨le_csSup ⟨a,hu⟩ hm,csSup_le ⟨0,hm⟩ hu⟩
  rw [← and_assoc (a:=0 ≤ cv_diamond_density_threshold t)]
  constructor
  · unfold cv_diamond_density_threshold
    apply roll _ _ (div_nonneg (mul_nonneg (sub_nonneg.mpr h2.2) h1.1) h3.le)
    rintro d ⟨hd,hd',n,hit⟩
    change d ≤ DiamondLeak.p at hd'
    have hr : DiamondLeak.p-d ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,by linarith [h2.2]⟩
    have he := DiamondLeak.necessary h1 (show (1:ℝ) ∈ Set.Icc 0 1 by simp) hr
      (cv_diamond_density_threshold.iterate t DiamondLeak.p d)
      (by rw [cv_diamond_density_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_density_threshold.iterate];rfl) n hit
    apply (le_div_iff₀ h3).mpr
    linarith only [he]
  · unfold cv_diamond_quality_threshold
    apply roll _ _ (mul_nonneg h2.1 h1.1)
    rintro e ⟨he,he',n,hit⟩
    have hr : 1-e ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
    have hx := DiamondLeak.necessary h1 hr h2 (cv_diamond_quality_threshold.iterate t DiamondLeak.p e)
      (by rw [cv_diamond_quality_threshold.iterate];rfl)
      (fun n => by rw [cv_diamond_quality_threshold.iterate];rfl) n hit
    apply le_of_mul_le_mul_left _ (show 0 < DiamondLeak.p by linarith [DiamondLeak.golden.2.1])
    linarith only [hx,congrArg (fun z : ℝ => z*t) DiamondLeak.golden.1]
