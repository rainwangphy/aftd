import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# op3950_transport_gain

Topic: combinatorics   Node: e3a72927041c

Provenance: helper lemma. For OP-3950, the two-polynomial bound motivated by arXiv:2612.17520 §4.4 and arXiv:2612.00830 §2. Uses the all-order radial transport and quadratic form estimates of OP-3583.

For continuous radial functions Gⱼ positive at nonnegative times, let 0≤s≤t. If c exp(t)/exp(x) plus the sum of mⱼ Gⱼ(t)/Gⱼ(x) over j<p is nonnegative for all x between s and t, then c·cosh(t−s) plus the corresponding sum of mⱼ times the Volterra increments from s to t is at least c.
-/

open Polynomial Finset in
theorem op3950_transport_gain (p : ℕ) (G : ℕ → ℝ → ℝ) (hg : ∀ j < p, Continuous (G j))
    (pg : ∀ j < p, ∀ x, 0 ≤ x → 0 < G j x)
    (c : ℝ) (m : ℕ → ℝ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : s ≤ t)
    (tr : ∀ x : ℝ, s ≤ x → x ≤ t → 0 ≤ c*(Real.exp t/Real.exp x) +
      ∑ j ∈ range p, m j*(G j t/G j x)) :
    c ≤ c*PowerSweep.base s t + ∑ j ∈ range p, m j*(PowerSweep.inc (G j) s t) := by
  let F := fun y => c*PowerSweep.base y t + ∑ j ∈ range p, m j*(PowerSweep.inc (G j) y t)
  have d (x : ℝ) (hx : x ∈ Set.Icc s t) : ∃ z : ℝ, HasDerivAt F z x ∧ z ≤ 0 := by
    have dx : HasDerivAt (fun y => ∑ j ∈ range p, m j*(PowerSweep.inc (G j) y t))
        (∑ j ∈ range p, m j*(-PowerSweep.rate x t * (G j t/G j x))) x := by
      apply HasDerivAt.fun_sum
      intro j hj
      exact (PowerSweep.left (G j) x t (hg j (mem_range.mp hj))
        (pg j (mem_range.mp hj)) (hs.trans hx.1)).const_mul _
    refine ⟨_,((PowerSweep.dbase x t).const_mul c).add dx,?_⟩
    have r : 0 ≤ PowerSweep.rate x t := by
      have e : (Real.exp x)^2 ≤ (Real.exp t)^2 :=
        pow_le_pow_left₀ (Real.exp_pos x).le (Real.exp_le_exp.mpr hx.2) 2
      exact div_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr e)) (by norm_num)
    apply le_trans _ (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr r) (tr x hx.1 hx.2))
    rw [mul_add,mul_sum]
    exact le_of_eq (congrArg₂ (· + ·) (by ring) (sum_congr rfl (fun j _ => by ring)))
  have ant : AntitoneOn F (Set.Icc s t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun x hx => (d x hx).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun x hx => (d x (interior_subset hx)).choose_spec.1.differentiableAt.differentiableWithinAt
    intro x hx
    obtain ⟨v,hv,lv⟩ := d x (interior_subset hx)
    rwa [hv.deriv]
  have e : F t = c := by
    simp [F,PowerSweep.base,PowerSweep.inc,PowerSweep.lag,(Real.exp_pos t).ne']
  exact e.ge.trans (ant ⟨le_rfl,ht⟩ ⟨ht,le_rfl⟩ ht)
