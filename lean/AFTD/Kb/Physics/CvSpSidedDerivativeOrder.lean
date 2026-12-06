import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvSpSidedQuadraticRemainder
import AFTD.Kb.Physics.CvSpLocalRationalBranches
import AFTD.Kb.Physics.CvNegativityHierarchicalUniqueTransitionSpMotifs

/-!
# cv_sp_sided_derivative_order

Topic: quantum_mechanics   Node: f60cdfb98d63

Provenance: helper lemma. One-sided slope ordering in the CV critical-window campaign OP-3076

At every interior input of every finite binary series-parallel CV tree, whenever the left and right derivatives exist, the left derivative does not exceed the right derivative.
-/

open Filter Set
open scoped Topology

namespace CVMaxSlope

theorem left_tie (f g : ℝ → ℝ) (r a b : ℝ) (hfg : f r = g r)
    (hf : HasDerivWithinAt f a (Iic r) r)
    (hg : HasDerivWithinAt g b (Iic r) r) :
    HasDerivWithinAt (fun x => max (f x) (g x)) (min a b) (Iic r) r := by
  apply HasDerivWithinAt.Iic_of_Iio
  apply (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).2
  have htf := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).1 hf.Iio_of_Iic
  have htg := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).1 hg.Iio_of_Iic
  have ht := htf.min htg
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_field, max_self, hfg]
  have hneg : x-r < 0 := sub_neg.mpr hx
  by_cases h : f x ≤ g x
  · rw [max_eq_right h, min_eq_right]
    exact div_le_div_of_nonpos_of_le hneg.le (by linarith)
  · have h' : g x ≤ f x := le_of_not_ge h
    rw [max_eq_left h', min_eq_left]
    exact div_le_div_of_nonpos_of_le hneg.le (by linarith)

theorem right_tie (f g : ℝ → ℝ) (r a b : ℝ) (hfg : f r = g r)
    (hf : HasDerivWithinAt f a (Ici r) r)
    (hg : HasDerivWithinAt g b (Ici r) r) :
    HasDerivWithinAt (fun x => max (f x) (g x)) (max a b) (Ici r) r := by
  apply HasDerivWithinAt.Ici_of_Ioi
  apply (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Ioi r by simp)).2
  have htf := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Ioi r by simp)).1 hf.Ioi_of_Ici
  have htg := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Ioi r by simp)).1 hg.Ioi_of_Ici
  have ht := htf.max htg
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp only [slope_def_field, max_self, hfg]
  have hpos : 0 < x-r := sub_pos.mpr hx
  by_cases h : f x ≤ g x
  · rw [max_eq_right h, max_eq_right]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  · have h' : g x ≤ f x := le_of_not_ge h
    rw [max_eq_left h', max_eq_left]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le

end CVMaxSlope

namespace CVMaxSlope

theorem sided_order (f g : ℝ → ℝ) (r aL aR bL bR : ℝ)
    (faL : HasDerivWithinAt f aL (Iic r) r)
    (faR : HasDerivWithinAt f aR (Ici r) r)
    (gbL : HasDerivWithinAt g bL (Iic r) r)
    (gbR : HasDerivWithinAt g bR (Ici r) r)
    (ha : aL ≤ aR) (hb : bL ≤ bR) :
    ∃ mL mR : ℝ, mL ≤ mR ∧
      HasDerivWithinAt (fun x => max (f x) (g x)) mL (Iic r) r ∧
      HasDerivWithinAt (fun x => max (f x) (g x)) mR (Ici r) r := by
  rcases lt_trichotomy (f r) (g r) with h | h | h
  · refine ⟨bL,bR,hb,?_,?_⟩
    · apply gbL.congr_of_eventuallyEq_of_mem _ (by simp)
      filter_upwards [faL.continuousWithinAt.eventually_lt gbL.continuousWithinAt h] with x hx
      exact max_eq_right hx.le
    · apply gbR.congr_of_eventuallyEq_of_mem _ (by simp)
      filter_upwards [faR.continuousWithinAt.eventually_lt gbR.continuousWithinAt h] with x hx
      exact max_eq_right hx.le
  · refine ⟨min aL bL,max aR bR,?_,left_tie f g r aL bL h faL gbL,right_tie f g r aR bR h faR gbR⟩
    exact (min_le_left ..).trans (ha.trans (le_max_left ..))
  · refine ⟨aL,aR,ha,?_,?_⟩
    · apply faL.congr_of_eventuallyEq_of_mem _ (by simp)
      filter_upwards [gbL.continuousWithinAt.eventually_lt faL.continuousWithinAt h] with x hx
      exact max_eq_left hx.le
    · apply faR.congr_of_eventuallyEq_of_mem _ (by simp)
      filter_upwards [gbR.continuousWithinAt.eventually_lt faR.continuousWithinAt h] with x hx
      exact max_eq_left hx.le

theorem parallel_deriv (f g m : ℝ → ℝ) (r A B M : ℝ) (s : Set ℝ)
    (hf : HasDerivWithinAt f A s r) (hg : HasDerivWithinAt g B s r)
    (hm : HasDerivWithinAt m M s r)
    (hden : m r+(1-f r)*(1-g r) ≠ 0) :
    HasDerivWithinAt (fun x => m x/(m x+(1-f x)*(1-g x)))
      ((M*((1-f r)*(1-g r))+m r*(A*(1-g r)+(1-f r)*B)) /
        (m r+(1-f r)*(1-g r))^2) s r := by
  have hD := hm.add ((hf.const_sub 1).mul (hg.const_sub 1))
  have hQ := hm.fun_div hD hden
  apply hQ.congr_deriv
  simp only [Pi.add_apply, Pi.mul_apply]
  congr 1 <;> ring

end CVMaxSlope


open Set
open scoped Topology
open cv_negativity_hierarchical_unique_transition_sp_motifs

namespace CVOrderWork

theorem uniqueness_left (f : ℝ → ℝ) (r a b : ℝ)
    (ha : HasDerivWithinAt f a (Iic r) r) (hb : HasDerivWithinAt f b (Iic r) r) : a=b := by
  exact (ha.derivWithin (uniqueDiffWithinAt_Iic r)).symm.trans (hb.derivWithin (uniqueDiffWithinAt_Iic r))

theorem uniqueness_right (f : ℝ → ℝ) (r a b : ℝ)
    (ha : HasDerivWithinAt f a (Ici r) r) (hb : HasDerivWithinAt f b (Ici r) r) : a=b := by
  exact (ha.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans (hb.derivWithin (uniqueDiffWithinAt_Ici r))

end CVOrderWork
open CVOrderWork

theorem cv_sp_sided_derivative_order (H : SeriesParallelTree) (r L R : ℝ) (hr : r ∈ Set.Ioo 0 1)
    (hL : HasDerivWithinAt (cv_eval H) L (Set.Iic r) r)
    (hR : HasDerivWithinAt (cv_eval H) R (Set.Ici r) r) : L ≤ R := by
  induction H generalizing L R with
  | leaf =>
    have hfL : HasDerivWithinAt (cv_eval .leaf) 1 (Iic r) r := by
      change HasDerivWithinAt (fun x : ℝ => x) 1 (Iic r) r
      exact hasDerivWithinAt_id r (Iic r)
    have hfR : HasDerivWithinAt (cv_eval .leaf) 1 (Ici r) r := by
      change HasDerivWithinAt (fun x : ℝ => x) 1 (Ici r) r
      exact hasDerivWithinAt_id r (Ici r)
    have eL := uniqueness_left _ r L 1 hL hfL
    have eR := uniqueness_right _ r R 1 hR hfR
    linarith
  | series A B ihA ihB =>
    obtain ⟨aL,aR,Ca,_,haL,haR,_,_⟩ := cv_sp_sided_quadratic_remainder A r hr
    obtain ⟨bL,bR,Cb,_,hbL,hbR,_,_⟩ := cv_sp_sided_quadratic_remainder B r hr
    have ha := ihA aL aR haL haR
    have hb := ihB bL bR hbL hbR
    have hpa := (pos_lt_one A r hr.1 hr.2).1.le
    have hpb := (pos_lt_one B r hr.1 hr.2).1.le
    have hSL : HasDerivWithinAt (cv_eval (.series A B))
        (aL*cv_eval B r+cv_eval A r*bL) (Iic r) r := by
      change HasDerivWithinAt (fun x : ℝ => cv_eval A x * cv_eval B x) _ (Iic r) r
      exact haL.fun_mul hbL
    have hSR : HasDerivWithinAt (cv_eval (.series A B))
        (aR*cv_eval B r+cv_eval A r*bR) (Ici r) r := by
      change HasDerivWithinAt (fun x : ℝ => cv_eval A x * cv_eval B x) _ (Ici r) r
      exact haR.fun_mul hbR
    have eL := uniqueness_left _ r L _ hL hSL
    have eR := uniqueness_right _ r R _ hR hSR
    rw [eL,eR]
    exact add_le_add (mul_le_mul_of_nonneg_right ha hpb) (mul_le_mul_of_nonneg_left hb hpa)
  | parallel A B ihA ihB =>
    obtain ⟨aL,aR,Ca,_,haL,haR,_,_⟩ := cv_sp_sided_quadratic_remainder A r hr
    obtain ⟨bL,bR,Cb,_,hbL,hbR,_,_⟩ := cv_sp_sided_quadratic_remainder B r hr
    have ha := ihA aL aR haL haR
    have hb := ihB bL bR hbL hbR
    obtain ⟨mL,mR,hm,hML,hMR⟩ := CVMaxSlope.sided_order (cv_eval A) (cv_eval B) r aL aR bL bR haL haR hbL hbR ha hb
    have hpa := pos_lt_one A r hr.1 hr.2
    have hpb := pos_lt_one B r hr.1 hr.2
    let m := max (cv_eval A r) (cv_eval B r)
    have hm0 : 0 < m := lt_max_of_lt_left hpa.1
    have ha0 : 0 < 1-cv_eval A r := sub_pos.mpr hpa.2
    have hb0 : 0 < 1-cv_eval B r := sub_pos.mpr hpb.2
    have hd0 : 0 < m+(1-cv_eval A r)*(1-cv_eval B r) := add_pos hm0 (mul_pos ha0 hb0)
    have hfL := CVMaxSlope.parallel_deriv (cv_eval A) (cv_eval B)
      (fun x => max (cv_eval A x) (cv_eval B x)) r aL bL mL (Iic r) haL hbL hML hd0.ne'
    have hfR := CVMaxSlope.parallel_deriv (cv_eval A) (cv_eval B)
      (fun x => max (cv_eval A x) (cv_eval B x)) r aR bR mR (Ici r) haR hbR hMR hd0.ne'
    change HasDerivWithinAt (cv_eval (.parallel A B)) _ (Iic r) r at hfL
    change HasDerivWithinAt (cv_eval (.parallel A B)) _ (Ici r) r at hfR
    have eL := uniqueness_left _ r L _ hL hfL
    have eR := uniqueness_right _ r R _ hR hfR
    rw [eL,eR]
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hd0)).2
    have hmterm := mul_le_mul_of_nonneg_right hm (mul_nonneg ha0.le hb0.le)
    have hatchild := mul_le_mul_of_nonneg_right ha hb0.le
    have hbchild := mul_le_mul_of_nonneg_left hb ha0.le
    have hchild := mul_le_mul_of_nonneg_left (add_le_add hatchild hbchild) hm0.le
    exact add_le_add hmterm hchild
