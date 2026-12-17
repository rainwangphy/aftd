import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# op3583_volterra_pointwise

Topic: combinatorics   Node: 9b07a2c78a94

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

For a finite set of positive continuous radial functions, nonnegativity of the initial angular sum and of its radial transports implies the pointwise sign of the test with Volterra factors. The constant harmonic contributes cosh(t−s).
-/

open Polynomial Finset in
theorem op3583_volterra_pointwise (p : ℕ) (G : ℕ → ℝ → ℝ) (hg : ∀ j < p, Continuous (G j))
    (pg : ∀ j < p, ∀ x, 0 ≤ x → 0 < G j x)
    (m : ℕ → ℝ) (seed : 0 ≤ 1 + ∑ j ∈ range p, m j)
    (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (tr : ∀ x : ℝ, s ≤ x → x ≤ t → 0 ≤ Real.exp t/Real.exp x +
      ∑ j ∈ range p, m j*(G j t/G j x)) :
    0 ≤ PowerSweep.base s t + ∑ j ∈ range p, m j*(1+PowerSweep.inc (G j) s t) := by
  let F := fun y => PowerSweep.base y t + ∑ j ∈ range p, m j*(1+PowerSweep.inc (G j) y t)
  have d (x : ℝ) (hx : x ∈ Set.Icc s t) : ∃ z : ℝ, HasDerivAt F z x ∧ z ≤ 0 := by
    have dx : HasDerivAt (fun y => ∑ j ∈ range p, m j*(1+PowerSweep.inc (G j) y t))
        (∑ j ∈ range p, m j*(-PowerSweep.rate x t * (G j t/G j x))) x := by
      apply HasDerivAt.fun_sum
      intro j hj
      exact ((PowerSweep.left (G j) x t (hg j (mem_range.mp hj))
        (pg j (mem_range.mp hj)) (hs.trans hx.1)).const_add 1).const_mul _
    refine ⟨_,(PowerSweep.dbase x t).add dx,?_⟩
    have r : 0 ≤ PowerSweep.rate x t := by
      have e : (Real.exp x)^2 ≤ (Real.exp t)^2 :=
        pow_le_pow_left₀ (Real.exp_pos x).le (Real.exp_le_exp.mpr hx.2) 2
      exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr e)) (by norm_num)
    apply le_trans _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r) (tr x hx.1 hx.2))
    rw [mul_add,mul_sum]
    exact le_of_eq (congrArg (_ + ·) (sum_congr rfl (fun j _ => by ring)))
  have ant : AntitoneOn F (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (d x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨v,hv,lv⟩ := d x (interior_subset hx)
    rwa [hv.deriv]
  have e : F t = 1 + ∑ j ∈ range p, m j := by
    simp [F,PowerSweep.base,PowerSweep.inc,PowerSweep.lag,(Real.exp_pos t).ne']
  exact le_trans (e.symm ▸ seed : 0 ≤ F t) (ant ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)
