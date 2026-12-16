import AFTD.Prelude
import AFTD.Kb.Tcs.JacobiFisherEndpointsNonneg
import AFTD.Kb.Tcs.JacobiFisherLastThreeFormulas
import AFTD.Kb.Tcs.JacobiFisherIterate
import AFTD.Kb.Tcs.ShiftedJacobiPolynomial
import AFTD.Kb.Tcs.JacobiFisherHarmonicSplit
import AFTD.Kb.Tcs.JacobiFisherHarmonicNonneg
import AFTD.Kb.Tcs.JacobiFisherShiftedForcing
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# jacobi_fisher_right_comparison

Topic: combinatorics   Node: 8b534738ff80

Provenance: helper lemma. OP-3727. Auxiliary result for the two-parameter Jacobi iterate problem motivated by arXiv:2612.17520, Section 4. Perturb by a positive constant. Maximize g f′−λ f to the right of the last zero, with λ=n(n+a+b−1) and g(t)=(a+b)t−a−d(1−t). Optimize d at x subject to g(x)≥0. The polynomial differential inequality rules out a nonnegative maximum.

Let a,b>0, n≥1 and f a polynomial with f(1)≥0 and Q at parameters a,b and degree n nonnegative on [0,1]. At x in that interval with (a+b)x≥a and z=(a+b)x−a, one has f(x)≥0 if (z+x)²−max(0,x−z)²≥4x(1−x)(n−1)(n+a+b).
-/

open Polynomial JF
namespace JFWing
noncomputable section
set_option maxHeartbeats 1400000
open Filter Topology
lemma right_sign {f : ℝ → ℝ} {x y z : ℝ} (h : x<y) (d : HasDerivAt f z x)
    (c : ∀ t ∈ Set.Icc x y, f x≤f t) : 0≤z := by
  apply ge_of_tendsto d.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr h))] with t ht h'
  have l : 0<t := ht
  have u : t<y-x := h'
  exact smul_nonneg (inv_nonneg.mpr l.le) (sub_nonneg.mpr
    (c (x+t) ⟨by linarith,by linarith⟩))

lemma compare (f : ℝ[X]) (a s l x d : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (h1 : 0<f.eval 1)
    (hl : 0<l) (hp : ∀ t : ℝ, x<t → 0 < s*t-a-d*(1-t))
    (test : ∀ t∈Set.Icc x 1, (l-s-d)*t-d*(s*t-a-d*(1-t))≤0)
    (h : ∀ t∈Set.Icc x 1, 0<t*(1-t)*(derivative (derivative f)).eval t+
      (a-s*t)*(derivative f).eval t+l*f.eval t) :
    0≤f.eval x := by
  by_contra! neg
  have root (y : ℝ) (hy : y≤1) (ny : f.eval y≤0) :
      ∃ z∈Set.Icc y 1, f.eval z=0 :=
    intermediate_value_Icc hy f.continuous.continuousOn ⟨ny,h1.le⟩
  let S := Set.Icc x 1 ∩ {t | f.eval t=0}
  have cmp : IsCompact S := isCompact_Icc.inter_right (isClosed_eq f.continuous continuous_const)
  have ne : S.Nonempty := by
    obtain ⟨z,hz,e⟩ := root x hx.2 neg.le
    exact ⟨z,hz,e⟩
  obtain ⟨r,⟨⟨xr,hr⟩,zr⟩,mr⟩ := cmp.exists_isMaxOn ne continuousOn_id
  change f.eval r=0 at zr
  have r1 : r<1 := lt_of_le_of_ne hr (by intro eq; rw [eq] at zr; linarith)
  have fr (t : ℝ) (ht : t∈Set.Icc r 1) : 0≤f.eval t := by
    by_contra! l
    obtain ⟨z,hz,e⟩ := root t ht.2 l.le
    have g : z≤r := mr (show z∈S from ⟨⟨xr.trans (ht.1.trans hz.1),hz.2⟩,e⟩)
    have : t=r := le_antisymm (hz.1.trans g) ht.1
    rw [this,zr] at l
    exact lt_irrefl _ l
  have xl : x<r := lt_of_le_of_ne xr (by intro e;rw [e,zr] at neg;linarith)
  let D := (C s*X-C a-C d*(1-X))*derivative f-C l*f
  have dr : 0≤D.eval r := by
    simp only [D,eval_sub,eval_mul,eval_C,eval_one,eval_X,zr,mul_zero,sub_zero]
    exact mul_nonneg (hp r xl).le (right_sign r1 (f.hasDerivAt r) (by rw [zr];exact fr))
  obtain ⟨t,ht,mt⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr hr) D.continuous.continuousOn
  have dt : 0≤D.eval t := dr.trans (mt (Set.left_mem_Icc.mpr hr))
  have tx : t∈Set.Icc x 1 := ⟨xr.trans ht.1,ht.2⟩
  have ds : t*(1-t)*(derivative D).eval t≤0 := by
    rcases ht.2.eq_or_lt with e|e
    · rw [e];simp
    have z : 0≤-((derivative D).eval t) := right_sign e (D.hasDerivAt t).neg (by
      intro u hu
      exact neg_le_neg (mt (show u∈Set.Icc r 1 from ⟨ht.1.trans hu.1,hu.2⟩)))
    exact mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hx.1.trans tx.1) (sub_nonneg.mpr ht.2)) (neg_nonneg.mp z)
  have pos := hp t (xl.trans_le ht.1)
  simp [D,derivative_mul] at ds dt
  have fp : 0≤(derivative f).eval t := by
    apply nonneg_of_mul_nonneg_right _ pos
    linarith only [dt,mul_nonneg hl.le (fr t ht)]
  have b := mul_nonpos_of_nonpos_of_nonneg (test t tx) (mul_nonneg (sub_nonneg.mpr ht.2) fp)
  linarith only [ds,b,mul_pos pos (h t tx),mul_le_mul_of_nonneg_left dt pos.le]

def cover (t z : ℝ) := (z+t)^2-(max 0 (t-z))^2

lemma slope (a s l x : ℝ) (ha : 0<a) (hs : 0 < s) (hx : x<1) (sg : a ≤ s*x)
    (hd : 4*x*(1-x)*(l-s) ≤ cover x (s*x-a)) :
    ∃ d : ℝ, (∀ t : ℝ, x<t → 0 < s*t-a-d*(1-t)) ∧
      ∀ t∈Set.Icc x 1, (l-s-d)*t-d*(s*t-a-d*(1-t))≤0 := by
  have x0 := pos_of_mul_pos_right (ha.trans_le sg) hs.le
  have hw := sub_pos.mpr hx
  let z := s*x-a
  have pz : 0≤z := sub_nonneg.mpr sg
  let d := (z+min z x)/(2*(1-x))
  have pd : 0≤d := div_nonneg (add_nonneg pz (le_min pz x0.le)) (by positivity)
  have eq : d*(2*(1-x))=z+min z x := div_mul_cancel₀ _ (by positivity)
  have init : (l-s-d)*x-d*(s*x-a-d*(1-x))≤0 := by
    apply nonpos_of_mul_nonpos_right _ (show 0<4*(1-x) by positivity)
    change 4*x*(1-x)*(l-s) ≤ (z+x)^2-(max 0 (x-z))^2 at hd
    change 4*(1-x)*((l-s-d)*x-d*(z-d*(1-x)))≤0
    rcases le_total z x with h|h
    · rw [min_eq_left h] at eq
      rw [max_eq_right (sub_nonneg.mpr h)] at hd
      linarith only [hd,congrArg (fun t => t*(2*d*(1-x)-2*x)) eq]
    rw [min_eq_right h] at eq
    rw [max_eq_left (sub_nonpos.mpr h)] at hd
    linarith only [hd,congrArg (fun t => (t-(z+x))^2) eq]
  refine ⟨d,?_,?_⟩
  · intro t ht
    have z0 : d*(1-x) ≤ s*x-a := by
      change d*(1-x)≤z
      linarith only [eq,min_le_left z x]
    linarith only [z0,mul_pos (add_pos_of_pos_of_nonneg hs pd) (sub_pos.mpr ht)]
  intro t ht
  apply nonpos_of_mul_nonpos_right _ x0
  linarith only [mul_nonpos_of_nonpos_of_nonneg init (x0.le.trans ht.1),
    mul_nonneg (sub_nonneg.mpr ht.1) (show 0≤d*(a+d) by positivity)]

end
end JFWing
set_option maxHeartbeats 2200000
set_option maxRecDepth 3200

theorem jacobi_fisher_right_comparison (a b n : ℝ) (ha : 0<a) (hb : 0<b) (hn : 1≤n)
    (f : ℝ[X]) (h1 : 0≤f.eval 1) (h : ∀ t∈Set.Icc (0:ℝ) 1, 0≤(Q a b n f).eval t)
    (x : ℝ) (hx : x∈Set.Icc (0:ℝ) 1) (sg : a≤(a+b)*x)
    (hd : 4*x*(1-x)*((n-1)*(n+a+b)) ≤ JFWing.cover x ((a+b)*x-a)) :
    0≤f.eval x := by
  rcases hx.2.eq_or_lt with e|e
  · rwa [e]
  let l := n*(n+a+b-1)
  have pl : 0<l := mul_pos (by linarith) (by linarith)
  obtain ⟨d,pd,td⟩ := JFWing.slope a (a+b) l x ha (by positivity) e sg (by
    rw [show l-(a+b)=(n-1)*(n+a+b) by unfold l; ring];exact hd)
  by_contra! neg
  let g := f-C (f.eval x/2)
  have g1 : 0<g.eval 1 := by simp only [g,eval_sub,eval_C];linarith
  suffices 0≤g.eval x by simp only [g,eval_sub,eval_C] at this; linarith
  apply JFWing.compare g a (a+b) l x d hx g1 pl pd td
  intro t ht
  have v := h t ⟨hx.1.trans ht.1,ht.2⟩
  simp [Q,L,σ,τ,g] at v ⊢
  have z := mul_neg_of_pos_of_neg pl neg
  unfold l at *
  linarith only [v,z]
