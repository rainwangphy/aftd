import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpLocalRationalBranches
import AFTD.Kb.RationalLocalQuadraticRemainder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# cv_sp_sided_quadratic_remainder

Topic: quantum_mechanics   Node: 2ef4c15888b5

Provenance: helper lemma. One-sided local regularity for OP-3076

At every interior input of any finite binary series-parallel tree, the evaluation has a left and a right derivative and a single nonnegative constant bounding each one-sided error by the squared distance, eventually on the corresponding closed half-line.
-/

open Polynomial Filter Asymptotics
open scoped Topology

private theorem cv_quadratic_branch_remainder (f : ℝ → ℝ) (r : ℝ) (s : Set ℝ) (hrs : r ∈ s)
    (p q : Polynomial ℝ) (hq : q.eval r ≠ 0)
    (hrep : ∀ᶠ x in 𝓝[s] r, f x = p.eval x/q.eval x) :
    ∃ D C : ℝ, 0 ≤ C ∧ HasDerivWithinAt f D s r ∧
      ∀ᶠ x in 𝓝[s] r, |f x-f r-D*(x-r)| ≤ C*|x-r|^2 := by
  obtain ⟨D,C,hC,hrem⟩ := rational_local_quadratic_remainder p q r hq
  let g (x : ℝ) := p.eval x/q.eval x
  have hbig : (fun x => g x-g r-D*(x-r)) =O[𝓝 r] (fun x => ‖x-r‖^2) := by
    apply Asymptotics.isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [hrem] with x hx
    simpa only [g,Real.norm_eq_abs,abs_pow,abs_abs] using hx
  have hlittle := hbig.trans_isLittleO (isLittleO_pow_sub_sub r (m := 2) (by decide))
  have hd : HasDerivAt g D r := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [smul_eq_mul, mul_comm] using hlittle
  have df : HasDerivWithinAt f D s r := hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hrep hrs
  have hcenter : f r = g r := by
    have h := (pure_le_nhdsWithin hrs) hrep
    exact h
  refine ⟨D,C,hC,df,?_⟩
  filter_upwards [hrep,hrem.filter_mono nhdsWithin_le_nhds] with x hx hbound
  simpa only [hx,hcenter,g] using hbound

theorem cv_sp_sided_quadratic_remainder (H : SeriesParallelTree) (r : ℝ) (hr : r ∈ Set.Ioo 0 1) :
    ∃ L R C : ℝ, 0 ≤ C ∧
      HasDerivWithinAt (cv_eval H) L (Set.Iic r) r ∧
      HasDerivWithinAt (cv_eval H) R (Set.Ici r) r ∧
      (∀ᶠ x in nhdsWithin r (Set.Iic r), |cv_eval H x-cv_eval H r-L*(x-r)| ≤ C*|x-r|^2) ∧
      (∀ᶠ x in nhdsWithin r (Set.Ici r), |cv_eval H x-cv_eval H r-R*(x-r)| ≤ C*|x-r|^2) := by
  obtain ⟨⟨p,q,hq,hleft⟩,⟨u,v,hv,hright⟩⟩ := cv_sp_local_rational_branches H r hr
  obtain ⟨L,C1,hC1,hL,hLrem⟩ := cv_quadratic_branch_remainder (cv_eval H) r (Set.Iic r) (by simp) p q hq.ne' hleft
  obtain ⟨R,C2,hC2,hR,hRrem⟩ := cv_quadratic_branch_remainder (cv_eval H) r (Set.Ici r) (by simp) u v hv.ne' hright
  refine ⟨L,R,max C1 C2,le_trans hC1 (le_max_left ..),hL,hR,?_,?_⟩
  · filter_upwards [hLrem] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  · filter_upwards [hRrem] with x hx
    exact hx.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
