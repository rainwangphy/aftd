import AFTD.Prelude
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# cv_diamond_truncated_moments

Topic: quantum_mechanics   Node: 2d8075e1ff67

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

For a probability law μ supported on [0,1] and 0≤a<1 let l be its mass strictly above a and r the mean of x times the indicator of x>a. With b=a/(1−a), the new mass strictly above b after one independent diamond step is at most 2l²−l⁴, and the new mean of x times the indicator of x>b is at most 2r²−r⁴+a(2l²−2r²).
-/

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def flag (a x : ℝ) : ℝ := if a < x then 1 else 0
def score (a x : ℝ) : ℝ := if a < x then x else 0
def avg (μ : Measure ℝ) (f : ℝ → ℝ) := ∫ x, f x ∂μ
def pin (a x y : ℝ) := flag a x * flag a y
def val (a x y : ℝ) := score a x * score a y
lemma lowPair {a x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ico (0:ℝ) 1) :
    (pin a x y = 1 ∧ val a x y = x*y) ∨ (pin a x y = 0 ∧ val a x y = 0 ∧ x*y ≤ a) := by
  unfold pin val flag score
  by_cases h : a < x
  · by_cases k : a < y
    · left; simp [h,k]
    · right
      simp only [h,k,if_true,if_false,mul_zero,true_and]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) hy.1]
  · right
    simp only [h,if_false,zero_mul,true_and]
    nlinarith [mul_nonneg (sub_nonneg.mpr hy.2) hx.1]

lemma lowJoin {a x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : a ∈ Ico (0:ℝ) 1) (xa : x ≤ a) (ya : y ≤ a) :
    cv_parallel x y ≤ a/(1-a) := by
  have ma : max x y ≤ a := max_le xa ya
  have ml : 0 ≤ max x y := hx.1.trans (le_max_left _ _)
  have h : 1-a ≤ max x y + (1-x)*(1-y) := by
    nlinarith only [le_max_left x y,ya,mul_nonneg hx.1 hy.1]
  have al := sub_pos.mpr ha.2
  exact (div_le_div_iff₀ (al.trans_le h) al).mpr (mul_le_mul ma h al.le ha.1)

def U (f : ℝ → ℝ) (v : Vec) := f (v 0)*f (v 1)
def V (f : ℝ → ℝ) (v : Vec) := f (v 2)*f (v 3)
def both (f : ℝ → ℝ) (v : Vec) := U f v + V f v - U f v*V f v
def err (a : ℝ) (v : Vec) := (U (flag a) v + V (flag a) v) - (U (score a) v + V (score a) v)

lemma point {a : ℝ} (ha : a ∈ Ico (0:ℝ) 1) (v : Vec) (hv : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    flag (a/(1-a)) (join v) ≤ both (flag a) v ∧
    score (a/(1-a)) (join v) ≤ both (score a) v + a*err a v := by
  let x := v 0*v 1
  let y := v 2*v 3
  have hx := prod (hv 0) (hv 1)
  have hy := prod (hv 2) (hv 3)
  have hi : cv_parallel x y ≤ x+y-x*y := by
    unfold x y
    linarith only [(bounds hx hy).2.1]
  have hs : score (a/(1-a)) (join v) ≤ x+y-x*y := by
    refine le_trans ?_ hi
    unfold score join
    split
    · exact le_rfl
    · exact (bounds hx hy).1.1
  have hf : flag (a/(1-a)) (join v) ≤ 1 := by unfold flag; split <;> norm_num
  have h1 := lowPair (hv 0) (hv 1) ha
  have h2 := lowPair (hv 2) (hv 3) ha
  unfold both err
  change (U (flag a) v = 1 ∧ U (score a) v = x) ∨ (U (flag a) v = 0 ∧ U (score a) v = 0 ∧ x ≤ a) at h1
  change (V (flag a) v = 1 ∧ V (score a) v = y) ∨ (V (flag a) v = 0 ∧ V (score a) v = 0 ∧ y ≤ a) at h2
  have xx : x ≤ 1 := hx.2
  have yy : y ≤ 1 := hy.2
  rcases h1 with ⟨e,b⟩ | ⟨e,b,l⟩ <;> rcases h2 with ⟨f,c⟩ | ⟨f,c,k⟩ <;> rw [e,b,f,c]
  · exact ⟨by linarith only [hf],by nlinarith only [hs,mul_nonneg ha.1 (by linarith : 0 ≤ 1+1-(x+y))]⟩
  · exact ⟨by linarith only [hf],by nlinarith only [hs,mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr xx)]⟩
  · exact ⟨by linarith only [hf],by nlinarith only [hs,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr yy)]⟩
  · have hh : join v ≤ a/(1-a) := lowJoin hx hy ha l k
    simp [flag,score,not_lt.mpr hh]
end
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def test (f : ℝ → ℝ) := Measurable f ∧ ∀ x ∈ Icc (0:ℝ) 1, f x ∈ Icc (0:ℝ) 1
lemma flagTest (a : ℝ) : test (flag a) := by
  refine ⟨Measurable.ite (measurableSet_Ioi) measurable_const measurable_const,?_⟩
  intro x hx
  unfold flag
  split <;> simp
lemma scoreTest (a : ℝ) : test (score a) := by
  refine ⟨Measurable.ite (measurableSet_Ioi) measurable_id measurable_const,?_⟩
  intro x hx
  unfold score
  split <;> simp [hx]

lemma avgInt {μ : Measure ℝ} (h : good μ) {f : ℝ → ℝ} (hf : test f) : Integrable f μ := by
  letI := h.1
  exact integr hf.1 (h.2.mono fun x hx => hf.2 x hx)
lemma joinInt {μ : Measure ℝ} (h : good μ) {f : ℝ → ℝ} (hf : test f) :
    Integrable (fun v => f (join v)) (law4 μ) ∧
    (∫ v, f (join v) ∂law4 μ) = avg (step μ) f := by
  letI := h.1
  haveI : IsProbabilityMeasure (law4 μ) := by unfold law4; infer_instance
  refine ⟨integr (hf.1.comp measurableJoin) ((copies h).mono
    fun v hv => hf.2 _ (bounds (prod (hv 0) (hv 1)) (prod (hv 2) (hv 3))).1),?_⟩
  exact (integral_map measurableJoin.aemeasurable hf.1.aestronglyMeasurable).symm
lemma avgBoth {μ : Measure ℝ} (h : good μ) {f : ℝ → ℝ} (hf : test f) :
    Integrable (fun v => U f v+V f v) (law4 μ) ∧
    (∫ v, U f v+V f v ∂law4 μ) = 2*(avg μ f)^2 ∧
    Integrable (both f) (law4 μ) ∧
    (∫ v, both f v ∂law4 μ) = 2*(avg μ f)^2-((avg μ f)^2)^2 := by
  letI := h.1
  haveI : IsProbabilityMeasure (law4 μ) := by unfold law4; infer_instance
  have hm := hf.1
  have ua : ∀ᵐ v ∂law4 μ, U f v ∈ Icc (0:ℝ) 1 := (copies h).mono fun v hv =>
    prod (hf.2 _ (hv 0)) (hf.2 _ (hv 1))
  have va : ∀ᵐ v ∂law4 μ, V f v ∈ Icc (0:ℝ) 1 := (copies h).mono fun v hv =>
    prod (hf.2 _ (hv 2)) (hf.2 _ (hv 3))
  have ia : Integrable (U f) (law4 μ) := integr (by unfold U; fun_prop) ua
  have ib : Integrable (V f) (law4 μ) := integr (by unfold V; fun_prop) va
  have ic : Integrable (fun v => U f v * V f v) (law4 μ) :=
    integr (by unfold U V; fun_prop) ((ua.and va).mono fun v hv => prod hv.1 hv.2)
  have ap : (∫ v, U f v ∂law4 μ) = (avg μ f)^2 := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ)
      (fun i x => if i.val < 2 then f x else (1:ℝ))
    simpa [Fin.prod_univ_succ,U,avg,law4,sq] using g
  have bp : (∫ v, V f v ∂law4 μ) = (avg μ f)^2 := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ)
      (fun i x => if i.val < 2 then (1:ℝ) else f x)
    simpa [Fin.prod_univ_succ,V,avg,law4,sq] using g
  have cp : (∫ v, U f v * V f v ∂law4 μ) = ((avg μ f)^2)^2 := by
    have g := integral_fin_nat_prod_eq_prod (μ:=fun _ : Fin 4 => μ) (fun _ x => f x)
    simpa [Fin.prod_univ_succ,U,V,avg,law4,pow_succ,mul_assoc] using g
  refine ⟨ia.add ib,by rw [integral_add ia ib,ap,bp,two_mul],(ia.add ib).sub ic,?_⟩
  unfold both
  erw [integral_sub (ia.add ib) ic,integral_add ia ib,ap,bp,cp,two_mul]
end
end DiamondLeak

open MeasureTheory DiamondLeak in
theorem cv_diamond_truncated_moments {μ : Measure ℝ} (h : DiamondLeak.good μ)
    {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) :
    let l := DiamondLeak.avg μ (DiamondLeak.flag a)
    let r := DiamondLeak.avg μ (DiamondLeak.score a)
    let b := a/(1-a)
    DiamondLeak.avg (DiamondLeak.step μ) (DiamondLeak.flag b) ≤ 2*l^2-(l^2)^2 ∧
    DiamondLeak.avg (DiamondLeak.step μ) (DiamondLeak.score b) ≤
       2*r^2-(r^2)^2 + a*(2*l^2-2*r^2) := by
  obtain ⟨la,lb,lc,ld⟩ := avgBoth h (flagTest a)
  obtain ⟨ra,rb,rc,rd⟩ := avgBoth h (scoreTest a)
  obtain ⟨ia,ib⟩ := joinInt h (flagTest (a/(1-a)))
  obtain ⟨ja,jb⟩ := joinInt h (scoreTest (a/(1-a)))
  constructor
  · rw [← ib,← ld]
    exact integral_mono_ae ia lc ((DiamondLeak.copies h).mono fun v hv => (DiamondLeak.point ha v hv).1)
  · have ie : Integrable (DiamondLeak.err a) (law4 μ) := la.sub ra
    have ee : (∫ v, DiamondLeak.err a v ∂law4 μ) = 2*(DiamondLeak.avg μ (DiamondLeak.flag a))^2-2*(DiamondLeak.avg μ (DiamondLeak.score a))^2 := by
      unfold DiamondLeak.err
      rw [integral_sub la ra,lb,rb]
    have it : Integrable (fun v => a*DiamondLeak.err a v) (law4 μ) := ie.const_mul a
    rw [← jb,← rd,← ee,← integral_const_mul,← integral_add rc it]
    exact integral_mono_ae ja (rc.add it) ((DiamondLeak.copies h).mono fun v hv => (DiamondLeak.point ha v hv).2)
