import AFTD.Prelude
import AFTD.Kb.Physics.CvSpDiamondDecorationTree
import AFTD.Kb.Physics.CvSpDiamondDecorationStructure
import AFTD.Kb.Physics.CvSpSidedDerivativeOrder
import AFTD.Kb.Physics.CvSpDiamondOneStepSlope
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvParallel

/-!
# cv_sp_diamond_decoration_slope_recurrence

Topic: quantum_mechanics   Node: 905a96003bac

Provenance: helper lemma. OP-3076, building on arXiv:2612.01750, Example 4.29; explicit fixed-threshold diamond decoration

At an interior fixed point of the diamond, the recursively decorated diamonds have left and right derivatives given by the stated affine recurrences, beginning with their common diamond derivative.
-/

open Set
open scoped Topology

namespace CVDiamondWork

theorem root_cubic (r : ℝ) (hr : r∈Ioo 0 1) (hfix : cv_eval cv_diamond_tree r=r) :
    r^3+r^2=1 := by
  have heval : cv_eval cv_diamond_tree r = r^2/(r^2+(1-r^2)^2) := by
    simp [cv_diamond_tree,cv_eval,cv_parallel,pow_two]
  have hden : 0<r^2+(1-r^2)^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hr.1) (sq_nonneg _)
  rw [heval] at hfix
  have heq := (div_eq_iff hden.ne').1 hfix
  have hfact : r*(1-r)*(r^3+r^2-1)=0 := by
    have h : r^2-r*(r^2+(1-r^2)^2)=0 := by linarith
    linear_combination h
  have hnz : r*(1-r) ≠ 0 := (mul_pos hr.1 (sub_pos.mpr hr.2)).ne'
  have h := (mul_eq_zero.mp hfact).resolve_left hnz
  linarith

theorem root_bounds (r : ℝ) (hr : r∈Ioo 0 1) (hc : r^3+r^2=1) :
    (3:ℝ)/4 < r ∧ r < 19/25 := by
  constructor
  · by_contra h
    have hle : r≤(3:ℝ)/4 := le_of_not_gt h
    have hsq : r^2≤((3:ℝ)/4)^2 := by
      gcongr
      exact hr.1.le
    have hcube : r^3≤((3:ℝ)/4)^3 := by
      gcongr
      exact hr.1.le
    norm_num at hsq hcube
    linarith
  · by_contra h
    have hle : (19:ℝ)/25≤r := le_of_not_gt h
    have hsq : ((19:ℝ)/25)^2≤r^2 := by gcongr
    have hcube : ((19:ℝ)/25)^3≤r^3 := by gcongr
    norm_num at hsq hcube
    linarith

theorem coefficient_bounds (r : ℝ) (hr : r∈Ioo 0 1) (hc : r^3+r^2=1) :
    1<2*r^2 ∧ 0<2*r^4 ∧ 2*r^2+4*(2*r^4)<4 := by
  obtain ⟨hl,hu⟩ := root_bounds r hr hc
  have hlo : ((3:ℝ)/4)^2<r^2 := by gcongr
  have hu2 : r^2<((19:ℝ)/25)^2 := by gcongr
  have hu4 : r^4<((19:ℝ)/25)^4 := by gcongr
  have hp : 0<r^4 := pow_pos hr.1 _
  constructor
  · norm_num at hlo; linarith
  constructor
  · linarith
  · norm_num at hu2 hu4
    linarith

end CVDiamondWork

namespace CVDiamondRecursive

def lower (r : ℝ) : ℕ → ℝ
  | 0 => 2*r^2+2*r^4
  | n+1 => 2*r^2+2*r^4*lower r n

def upper (r : ℝ) : ℕ → ℝ
  | 0 => 2*r^2+2*r^4
  | n+1 => 2*r^4+2*r^2*upper r n

theorem fixed (r : ℝ) (hfix : cv_eval cv_diamond_tree r=r) :
    ∀ n : ℕ, cv_eval (cv_sp_diamond_decoration_tree n) r=r := by
  intro n
  induction n with
  | zero => exact hfix
  | succ n ih =>
    change cv_parallel (r*r) (cv_eval (cv_sp_diamond_decoration_tree n) r *
      cv_eval (cv_sp_diamond_decoration_tree n) r) = r
    rw [ih]
    change cv_parallel (r*r) (r*r)=r at hfix
    exact hfix

theorem slopes (r : ℝ) (hr : r∈Ioo 0 1) (hfix : cv_eval cv_diamond_tree r=r) :
    ∀ n : ℕ, 1≤lower r n ∧ 1≤upper r n ∧
      HasDerivWithinAt (cv_eval (cv_sp_diamond_decoration_tree n)) (lower r n) (Iic r) r ∧
      HasDerivWithinAt (cv_eval (cv_sp_diamond_decoration_tree n)) (upper r n) (Ici r) r := by
  have hc := CVDiamondWork.root_cubic r hr hfix
  obtain ⟨hA,hB,hAB⟩ := CVDiamondWork.coefficient_bounds r hr hc
  intro n
  induction n with
  | zero =>
    have hidL : HasDerivWithinAt (fun x : ℝ => x) 1 (Iic r) r := hasDerivWithinAt_id r _
    have hidR : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici r) r := hasDerivWithinAt_id r _
    have h := cv_sp_diamond_one_step_slope (fun x : ℝ => x) r 1 1 hr.1 hc rfl le_rfl le_rfl hidL hidR
    have hnum : 1≤2*r^2+2*r^4 := by linarith
    refine ⟨hnum,hnum,?_,?_⟩
    · change HasDerivWithinAt (fun x : ℝ => cv_parallel (x*x) (x*x)) _ (Iic r) r
      simpa [lower] using h.1
    · change HasDerivWithinAt (fun x : ℝ => cv_parallel (x*x) (x*x)) _ (Ici r) r
      simpa [upper,add_comm] using h.2
  | succ n ih =>
    obtain ⟨ihL,ihR,hL,hR⟩ := ih
    have hfr := fixed r hfix n
    have h := cv_sp_diamond_one_step_slope (cv_eval (cv_sp_diamond_decoration_tree n)) r _ _ hr.1 hc hfr ihL ihR hL hR
    have hpL : 0≤lower r n := le_trans (by norm_num) ihL
    have hpR : 0≤upper r n := le_trans (by norm_num) ihR
    have haL := mul_nonneg hB.le hpL
    refine ⟨?_,?_,?_,?_⟩
    · change 1≤2*r^2+2*r^4*lower r n
      linarith
    · change 1≤2*r^4+2*r^2*upper r n
      have hA0 : 0≤2*r^2 := le_trans (by norm_num) hA.le
      have := mul_le_mul_of_nonneg_left ihR hA0
      linarith
    · change HasDerivWithinAt (fun x : ℝ => cv_parallel (x*x)
        (cv_eval (cv_sp_diamond_decoration_tree n) x * cv_eval (cv_sp_diamond_decoration_tree n) x)) _ (Iic r) r
      exact h.1
    · change HasDerivWithinAt (fun x : ℝ => cv_parallel (x*x)
        (cv_eval (cv_sp_diamond_decoration_tree n) x * cv_eval (cv_sp_diamond_decoration_tree n) x)) _ (Ici r) r
      exact h.2

end CVDiamondRecursive

open CVDiamondRecursive

theorem cv_sp_diamond_decoration_slope_recurrence (r : ℝ) (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval cv_diamond_tree r = r) :
    ∃ L R : ℕ → ℝ,
      L 0 = 2*r^2+2*r^4 ∧ R 0 = 2*r^2+2*r^4 ∧
      (∀ n, L (n+1) = 2*r^2+2*r^4*L n) ∧
      (∀ n, R (n+1) = 2*r^4+2*r^2*R n) ∧
      (∀ n, HasDerivWithinAt (cv_eval (cv_sp_diamond_decoration_tree n)) (L n) (Set.Iic r) r ∧
        HasDerivWithinAt (cv_eval (cv_sp_diamond_decoration_tree n)) (R n) (Set.Ici r) r) := by
  refine ⟨lower r,upper r,rfl,rfl,?_,?_,?_⟩
  · intro n; rfl
  · intro n; rfl
  · intro n
    exact ⟨(slopes r hr hfix n).2.2.1,(slopes r hr hfix n).2.2.2⟩
