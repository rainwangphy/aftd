import AFTD.Prelude
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvDiamondDeficitSandwich
import AFTD.Kb.Physics.CvDiamondCriticalThresholdUpper
import AFTD.Kb.Tcs.F

/-!
# cv_diamond_two_levels

Topic: quantum_mechanics   Node: 8538c3853c2a

Provenance: helper lemma. Derived here for OP-3953, a question about critical diamond recursions proposed here. The parallel rule is from arXiv:2612.01750. The critical perturbations and their asymptotic comparison are a separate problem.

For a probability law μ supported on [0,1], write mass μ x for its probability on [x,1]. Suppose a ≥ b > 0 and 0 ≤ r ≤ w with mass μ a ≥ r and mass μ b ≥ w. Put u=r(2w−r) and v=ab. For the diamond step with four independent draws, the new masses at a², v and min(a²,v+v²(1−v)) are at least 2r²−r⁴, 2u−u², and 2r²−r⁴+(u−r²)² respectively.
-/

namespace DiamondLeak
open MeasureTheory Filter Set
noncomputable section
def mass (μ : Measure ℝ) (u : ℝ) := μ.real (Icc u 1)
def ser (w : ℝ × ℝ) := w.1*w.2
def par (w : ℝ × ℝ) := cv_parallel w.1 w.2
def series (μ : Measure ℝ) := (μ.prod μ).map ser
lemma mser : Measurable ser := by unfold ser; fun_prop
lemma mpar : Measurable par := by unfold par cv_parallel; fun_prop
lemma splitLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    step μ = ((series μ).prod (series μ)).map par := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → Vec := fun v => ![v.1.1,v.1.2,v.2.1,v.2.2]
  have mf : Measurable F := by
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp [F] <;> fun_prop
  have eq : law4 μ = ((μ.prod μ).prod (μ.prod μ)).map F := by
    apply Measure.pi_eq
    intro s hs
    rw [Measure.map_apply mf (MeasurableSet.univ_pi hs)]
    have he : F ⁻¹' (univ.pi s) = (s 0 ×ˢ s 1) ×ˢ (s 2 ×ˢ s 3) := by
      ext v
      simp [Set.mem_pi, Fin.forall_fin_succ,F,and_assoc]
    rw [he,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod]
    simp [Fin.prod_univ_succ,mul_assoc]
  unfold step series
  rw [eq,Measure.map_map measurableJoin mf,Measure.map_prod_map _ _ mser mser,
    Measure.map_map mpar (mser.prodMap mser)]
  rfl
lemma total {μ : Measure ℝ} (h : good μ) : mass μ 0 = 1 := by
  letI := h.1
  have h' : Icc (0:ℝ) 1 ∈ ae μ := h.2
  unfold mass
  rw [measureReal_def,measure_congr (show Icc (0:ℝ) 1 =ᵐ[μ] univ from h.2.mono fun x hx => propext (iff_of_true hx (mem_univ x))),measure_univ,ENNReal.toReal_one]

lemma seriesGood {μ : Measure ℝ} (h : good μ) : good (series μ) := by
  letI := h.1
  refine ⟨Measure.isProbabilityMeasure_map mser.aemeasurable,?_⟩
  apply (ae_map_iff mser.aemeasurable measurableSet_Icc).mpr
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.2,Measure.quasiMeasurePreserving_snd.ae h.2] with w a b
  exact prod a b
end
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
def cross (a b : ℝ) := ((Icc a 1) ×ˢ (Icc b 1)) ∪ ((Icc b 1) ×ˢ (Icc a 1))
lemma crossMass (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (ba : b ≤ a) :
    (μ.prod μ).real (cross a b) = mass μ a * (2*mass μ b-mass μ a) := by
  have h := measureReal_union_add_inter (μ:=μ.prod μ) (s:=Icc a 1 ×ˢ Icc b 1)
    (t:=Icc b 1 ×ˢ Icc a 1) (measurableSet_Icc.prod measurableSet_Icc)
  have e : (Icc a 1 ×ˢ Icc b 1) ∩ (Icc b 1 ×ˢ Icc a 1) = Icc a 1 ×ˢ Icc a 1 := by
    ext y
    simp only [Set.mem_inter_iff,Set.mem_prod,Set.mem_Icc]
    grind
  rw [e,measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod] at h
  unfold mass cross
  linarith only [h]

lemma leTail {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) {s : Set (ℝ × ℝ)} {u : ℝ} (h : ∀ v ∈ s, f v ∈ Icc u 1) :
    (μ.prod μ).real s ≤ mass ((μ.prod μ).map f) u := by
  unfold mass
  rw [measureReal_def,measureReal_def,Measure.map_apply hf measurableSet_Icc]
  exact measureReal_mono (show s ⊆ f ⁻¹' Icc u 1 from fun v hv => h v hv)

lemma anti (μ : Measure ℝ) [IsProbabilityMeasure μ] {u v : ℝ} (h : u ≤ v) :
    mass μ v ≤ mass μ u :=
  measureReal_mono (Icc_subset_Icc_left h)

lemma serTail {μ : Measure ℝ} (h : good μ) {a b r w : ℝ} (bl : 0 ≤ b) (ba : b ≤ a)
    (rl : 0 ≤ r) (hr : r ≤ mass μ a) (hw : w ≤ mass μ b) :
    r*(2*w-r) ≤ mass (series μ) (a*b) := by
  letI := h.1
  apply le_trans _ (leTail (μ:=μ) mser (s:=cross a b) ?_)
  · rw [crossMass μ ba]
    have m := anti μ ba
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr m),
      sq_nonneg (mass μ a-r),mul_nonneg rl (sub_nonneg.mpr hw)]
  rintro ⟨x,y⟩ (⟨⟨hx,xx⟩,⟨hy,yy⟩⟩|⟨⟨hx,xx⟩,⟨hy,yy⟩⟩)
  · exact ⟨mul_le_mul hx hy bl (bl.trans (ba.trans hx)),
      (prod ⟨bl.trans (ba.trans hx),xx⟩ ⟨bl.trans hy,yy⟩).2⟩
  · rw [mul_comm a]
    exact ⟨mul_le_mul hx hy (bl.trans ba) (bl.trans hx),
      (prod ⟨bl.trans hx,xx⟩ ⟨bl.trans (ba.trans hy),yy⟩).2⟩
end
end DiamondLeak

namespace DiamondLeak
open MeasureTheory Set
noncomputable section
lemma atLeast {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    max x y ≤ cv_parallel x y := by
  have h : 0 < max x y + (1-x)*(1-y) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (y-1/2),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hy.2)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (x-1/2),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hx.2)]
  apply (le_div_iff₀ h).mpr
  apply mul_le_of_le_one_right (hx.1.trans (le_max_left _ _))
  rcases le_total x y with h|h
  · rw [max_eq_right h]; nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hy.2)]
  · rw [max_eq_left h]; nlinarith [mul_nonneg hy.1 (sub_nonneg.mpr hx.2)]

lemma improved {x y b : ℝ} (hx : x ∈ Icc b 1) (hy : y ∈ Icc b 1)
    (hb : 0 < b) : b+b^2*(1-b) ≤ cv_parallel x y := by
  let m := max x y
  let d := (1-x)*(1-y)
  have bm : b ≤ m := hx.1.trans (le_max_left _ _)
  have hd : 0 ≤ d := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have bu := hx.1.trans hx.2
  have dm : d ≤ (1-b)^2 := by
    rw [sq]
    exact mul_le_mul (by linarith [hx.1] : 1-x ≤ 1-b) (by linarith [hy.1] : 1-y ≤ 1-b)
      (sub_nonneg.mpr hy.2) (sub_nonneg.mpr bu)
  have h1 : b+b^2*(1-b) ≤ b/(b+(1-b)^2) := by
    apply (le_div_iff₀ (by positivity : 0 < b+(1-b)^2)).mpr
    nlinarith only [mul_nonneg (pow_nonneg hb.le 3) (sq_nonneg (1-b))]
  refine h1.trans ((div_le_div_iff₀ (by positivity : 0 < b+(1-b)^2)
    (by linarith : 0 < m+d)).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left dm hb.le,mul_le_mul_of_nonneg_right bm (sq_nonneg (1-b))]

lemma parOne {μ : Measure ℝ} (h : good μ) {a r : ℝ} (al : 0 ≤ a)
    (hr : r ≤ mass μ a) :
    2*r-r^2 ≤ mass ((μ.prod μ).map par) a := by
  letI := h.1
  apply le_trans _ (leTail (μ:=μ) mpar (s:=cross a 0) ?_)
  · rw [crossMass μ al,total h]
    have m := (anti μ al).trans_eq (total h)
    nlinarith [sq_nonneg (mass μ a-r),mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr m)]
  rintro ⟨x,y⟩ (⟨hx,hy⟩|⟨hx,hy⟩)
  · have x0 := Icc_subset_Icc_left al hx
    exact ⟨hx.1.trans ((le_max_left _ _).trans (atLeast x0 hy)),(bounds x0 hy).1.2⟩
  · have y0 := Icc_subset_Icc_left al hy
    exact ⟨hy.1.trans ((le_max_right _ _).trans (atLeast hx y0)),(bounds hx y0).1.2⟩

lemma parTwo {μ : Measure ℝ} (h : good μ) {a b c r w : ℝ} (bl : 0 < b) (ba : b ≤ a)
    (ca : c ≤ a) (cb : c ≤ b+b^2*(1-b)) (rw' : r ≤ w)
    (hr : r ≤ mass μ a) (hw : w ≤ mass μ b) :
    2*r-r^2+(w-r)^2 ≤ mass ((μ.prod μ).map par) c := by
  letI := h.1
  let s := Icc b 1 \ Icc a 1
  apply le_trans _ (leTail (μ:=μ) mpar (s:=cross a 0 ∪ s ×ˢ s) ?_)
  · have ds : Disjoint (cross a 0) (s ×ˢ s) := by
      apply disjoint_left.mpr
      rintro ⟨x,y⟩ (⟨hx,hy⟩|⟨hx,hy⟩) ⟨h1,h2⟩
      · exact h1.2 hx
      · exact h2.2 hy
    have ms : MeasurableSet s := measurableSet_Icc.diff measurableSet_Icc
    rw [measureReal_union ds (ms.prod ms),crossMass μ (bl.le.trans ba),total h,
      measureReal_prod_prod,show μ.real s = mass μ b - mass μ a from
        measureReal_sdiff (Icc_subset_Icc_left ba) measurableSet_Icc]
    have m := (anti μ bl.le).trans_eq (total h)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr m),
      mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr rw'),sq_nonneg (mass μ b-w)]
  rintro ⟨x,y⟩ ((⟨hx,hy⟩|⟨hx,hy⟩)|⟨hx,hy⟩)
  · have x0 := Icc_subset_Icc_left (bl.le.trans ba) hx
    exact ⟨ca.trans (hx.1.trans ((le_max_left _ _).trans (atLeast x0 hy))),(bounds x0 hy).1.2⟩
  · have y0 := Icc_subset_Icc_left (bl.le.trans ba) hy
    exact ⟨ca.trans (hy.1.trans ((le_max_right _ _).trans (atLeast hx y0))),(bounds hx y0).1.2⟩
  · exact ⟨cb.trans (improved hx.1 hy.1 bl),
      (bounds (Icc_subset_Icc_left bl.le hx.1) (Icc_subset_Icc_left bl.le hy.1)).1.2⟩
end
end DiamondLeak

open MeasureTheory Set DiamondLeak in
theorem cv_diamond_two_levels {μ : Measure ℝ} (h : DiamondLeak.good μ) {a b r w : ℝ}
    (bl : 0 < b) (ba : b ≤ a) (rl : 0 ≤ r) (rw' : r ≤ w)
    (hr : r ≤ DiamondLeak.mass μ a) (hw : w ≤ DiamondLeak.mass μ b) :
    let u := r*(2*w-r)
    let v := a*b
    2*r^2-(r^2)^2 ≤ DiamondLeak.mass (DiamondLeak.step μ) (a*a) ∧
    2*u-u^2 ≤ DiamondLeak.mass (DiamondLeak.step μ) v ∧
    2*r^2-(r^2)^2+(u-r^2)^2 ≤ DiamondLeak.mass (DiamondLeak.step μ) (min (a*a) (v+v^2*(1-v))) := by
  letI := h.1
  have al := bl.trans_le ba
  have h1 : r^2 ≤ DiamondLeak.mass (DiamondLeak.series μ) (a*a) := by
    convert serTail h al.le le_rfl rl hr hr using 1
    ring
  have h2 := serTail h bl.le ba rl hr hw
  rw [splitLaw]
  exact ⟨parOne (seriesGood h) (by positivity) h1,parOne (seriesGood h) (by positivity) h2,
    parTwo (seriesGood h) (by positivity) (mul_le_mul_of_nonneg_left ba al.le)
      (min_le_left _ _) (min_le_right _ _) (by nlinarith) h1 h2⟩
