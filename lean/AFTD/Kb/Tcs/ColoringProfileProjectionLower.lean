import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileRowRecurrence
import AFTD.Kb.Tcs.ColoringProfileRunningToNested
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.IsGraphIndepRadius
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_projection_lower

Topic: information   Node: 0b2bc6b90237

Provenance: original. Related work: OP-4256, IN-2886. Unequal sizes, toward coloring_profile_nested_shared_optimum. Whole-row deletion at the first zero from OP-3937, motivated by arXiv:2612.27023 Theorem IV.13 and arXiv:2612.29650 Theorem 11. Iterate the all-query projection bound on a sequence of scalar budgets. The complement of the anchor gives the exact final query excess at a first zero. Scale every budget linearly with the activity to rule out any earlier zero. This converts the unequal-size chain recurrence without a monotonicity constraint on successive loads into a universal lower certificate for the radius. Experiment 84300 tested sharpness against exact finite chain optimization.

Let F be any finite set of rows on Fin n, R an anchor, and r an independence radius of the covered graph of insert R F. Let 0<z<1. Suppose the rows of F admit a budget E at z as defined by ColoringProjection.Budget. Begin at zero for no rows. Each time a row of size m is inserted, the previous value B may be replaced by L if mz<1, mz+L≤1, L≤mz+z, and B+jz≤(1−mz+jz)(L+jz) for every integer 0≤j≤m. If the final E≤1−|R|z, then z≤r. There is no restriction on the incidence pattern of F and R.
-/

namespace ColoringProjection
open Finset

lemma safe_empty {n : ℕ} {z : ℝ} (zl : z < 1) :
    Safe (∅ : Finset (Finset (Fin n))) z 0 := by
  intro W r G
  have shr (A : Finset (Fin n)) (x : Fin n) :
      A \ ColoringScan.N ∅ x = A := by simp [ColoringScan.N]
  have pos (A : Finset (Fin n)) : 0 < W A := by
    induction A using Finset.induction_on with
    | empty => rw [r.1]; exact zero_lt_one
    | @insert x A hx ih =>
      rw [r.2 A x hx,shr,show W A - z * W A = (1-z) * W A by ring]
      exact mul_pos (sub_pos.mpr zl) ih
  have one (x : Fin n) : ratio ∅ W G x = 1 := by
    rw [ratio,shr,div_self (pos G).ne']
  exact ⟨pos G,by simp [charge,one]⟩

lemma safe_budget {n : ℕ} {F : Finset (Finset (Fin n))} {z E : ℝ}
    (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) : Safe F z E := by
  induction bd with
  | empty => exact safe_empty zl
  | add _ al ih => exact coloring_profile_projection_step zp zl ih al

end ColoringProjection

open ColoringProjection Finset in
theorem coloring_profile_projection_bound {n : ℕ} {F : Finset (Finset (Fin n))}
    {R : Finset (Fin n)} {z E : ℝ}
    (hz : IsGraphIndepRadius (coloring_profile_covered_graph (insert R F)) z)
    (zl : z < 1) (bd : Budget z F E) : 1 - (R.card:ℝ)*z ≤ E := by
  classical
  obtain ⟨W,_,hw⟩ := coloring_profile_indep_recurrence F z
  obtain ⟨W',ev,hw'⟩ := coloring_profile_indep_recurrence (insert R F) z
  have r : Rec F z W := hw
  have r' : Rec (insert R F) z W' := hw'
  have safe := safe_budget hz.1 zl bd W r
  have pos (A : Finset (Fin n)) : 0 < W A := (safe A).1
  have eq := eval_row r r' pos univ
  have zero : W' univ = 0 := ev.trans hz.2.1
  rw [zero,univ_inter] at eq
  have tight := (mul_eq_zero.mp eq.symm).resolve_right (pos (univ \ R)).ne'
  have bound := (safe (univ \ R)).2
  rw [show univ \ (univ \ R) = R by ext x; simp] at bound
  linarith only [tight,bound]


namespace ColoringProjection
open Finset

lemma shrink {n : ℕ} {F : Finset (Finset (Fin n))} {z E q : ℝ}
    (zp : 0 < z) (bd : Budget z F E) (qp : 0 < q) (qb : q ≤ 1) :
    0 ≤ E ∧ Budget (q*z) F (q*E) := by
  induction bd with
  | empty => rw [mul_zero]; exact ⟨le_rfl,Budget.empty⟩
  | @add F R E L bd al ih =>
    obtain ⟨ss,sl,ls,grid⟩ := al
    have bound := grid 0 (Nat.zero_le _)
    simp only [Nat.cast_zero,zero_mul,add_zero,sub_zero] at bound
    have ln : 0 ≤ L := by
      by_contra! neg
      exact (not_lt.mpr (ih.1.trans bound)) (mul_neg_of_pos_of_neg (sub_pos.mpr ss) neg)
    have sz := mul_le_mul_of_nonneg_right qb (show 0 ≤ (R.card:ℝ)*z by positivity)
    refine ⟨ln,Budget.add ih.2 ⟨?_,?_,?_,?_⟩⟩
    · linarith only [sz,ss]
    · linarith only [sz,sl,mul_le_mul_of_nonneg_right qb ln]
    · linarith only [mul_le_mul_of_nonneg_left ls qp.le]
    intro j hj
    have lo : 0 ≤ (R.card:ℝ)*z - (j:ℝ)*z :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) zp.le)
    have room : 0 ≤ q*(1-q)*((R.card:ℝ)*z-(j:ℝ)*z)*(L+(j:ℝ)*z) :=
      mul_nonneg (mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr qb)) lo) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (grid j hj) qp.le,room]

end ColoringProjection

open ColoringProjection Finset in
theorem coloring_profile_projection_lower {n : ℕ} {F : Finset (Finset (Fin n))}
    {R : Finset (Fin n)} {z E r : ℝ}
    (hr : IsGraphIndepRadius (coloring_profile_covered_graph (insert R F)) r)
    (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) (target : E ≤ 1 - (R.card:ℝ)*z) :
    z ≤ r := by
  by_contra! lt
  let q := r/z
  have qp : 0 < q := div_pos hr.1 zp
  have qb : q < 1 := (div_lt_one zp).mpr lt
  have eq : q*z = r := div_mul_cancel₀ _ zp.ne'
  have b := (shrink zp bd qp qb.le).2
  rw [eq] at b
  have lb := coloring_profile_projection_bound hr (lt.trans zl) b
  rw [← eq] at lb
  linarith only [lb,mul_le_mul_of_nonneg_left target qp.le,qb]
