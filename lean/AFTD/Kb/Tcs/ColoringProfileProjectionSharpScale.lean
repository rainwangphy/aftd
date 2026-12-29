import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionLower
import AFTD.Kb.Tcs.ColoringProfileProjectionCuts
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_sharp_scale

Topic: information   Node: 035750a8db8f

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Preserve the scale of the least positive charge on moving to an earlier zero. At a grid test with load l and complement a>0 use a≥z and (1−a)L≥la to pay the new slack. For the charge use a single neighboring letter and ratio monotonicity. See High.md (5) and Discrete.md.

Take any 0<z<1, 0<q≤1 and row family F on Fin n satisfying ColoringProjection.Budget z F E. For w=q²(1−z)/(1−qz), the family satisfies Budget at qz with bound wE. For any W satisfying the signed recurrence on F at qz and any letter sets G and O, the charge on O relative to G at qz divided by w is zero or at least z²/(1−z).
-/

namespace ColoringDiff
open ColoringProjection Finset
noncomputable section

variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : Finset (Fin n) → ℝ} {z E q : ℝ}

lemma charge_floor (zp : 0 < z) (zl : z < 1) (r : Rec F z W)
    (pos : ∀ A, 0 < W A) (G O : Finset (Fin n)) :
    charge F W z G O = 0 ∨ z^2 ≤ (1-z)*charge F W z G O := by
  by_cases h : ∃ x ∈ O, ∃ y ∈ G, y ∈ ColoringScan.N F x
  · right
    obtain ⟨x,hx,y,hy,hit⟩ := h
    have v : W {y} = 1-z := by
      simpa [r.1] using r.2 ∅ y (notMem_empty _)
    have miss : ({y} : Finset (Fin n)) \ ColoringScan.N F x = ∅ := by
      ext i
      simp only [mem_sdiff,mem_singleton,notMem_empty,iff_false]
      rintro ⟨rfl,p⟩
      exact p hit
    have low := (covMonotone zp r pos G {y} (singleton_subset_iff.mpr hy)).1 x
    unfold ratio at low
    rw [miss,r.1,v] at low
    have bound : 1 ≤ ratio F W G x*(1-z) := (div_le_iff₀ (sub_pos.mpr zl)).mp low
    have one : ratio F W G x-1 ≤ ∑ i ∈ O, (ratio F W G i-1) :=
      single_le_sum (f := fun i => ratio F W G i-1)
        (fun i _ => sub_nonneg.mpr (ratio_ge zp r pos G i)) hx
    unfold charge
    linarith only [mul_le_mul_of_nonneg_left bound zp.le,
      mul_le_mul_of_nonneg_left one (mul_nonneg (sub_nonneg.mpr zl.le) zp.le)]
  left
  have eq (x : Fin n) (hx : x ∈ O) : ratio F W G x-1 = 0 := by
    have e : G \ ColoringScan.N F x = G := by
      ext i
      exact ⟨fun p => (mem_sdiff.mp p).1,fun p => mem_sdiff.mpr
        ⟨p,fun a => h ⟨x,hx,i,p,a⟩⟩⟩
    rw [ratio,e,div_self (pos G).ne',sub_self]
  rw [charge,sum_eq_zero eq,mul_zero]

lemma sharp_budget (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) (qp : 0 < q) (qb : q ≤ 1) :
    Budget (q*z) F (q^2*(1-z)/(1-q*z)*E) := by
  have le := mul_le_mul_of_nonneg_right qb zp.le
  have pos : 0 < 1-q*z := by linarith only [le,zl]
  have z1 := sub_pos.mpr zl
  let w := q^2*(1-z)/(1-q*z)
  have wp : 0 < w := div_pos (mul_pos (pow_pos qp _) z1) pos
  have wq : w ≤ q := by
    apply (div_le_iff₀ pos).mpr
    linarith only [mul_nonneg qp.le (sub_nonneg.mpr qb)]
  induction bd with
  | empty => rw [mul_zero]; exact Budget.empty
  | @add F R E L bd al ih =>
    have ln := (quad zp (Budget.add bd al) qp qb).1
    have en := (quad zp bd qp qb).1
    obtain ⟨ss,sl,ls,grid⟩ := al
    have sz := mul_le_mul_of_nonneg_right qb (show 0 ≤ (R.card:ℝ)*z by positivity)
    have step := mul_le_mul_of_nonneg_right wq ln
    refine Budget.add ih ⟨?_,?_,?_,?_⟩
    · linarith only [sz,ss]
    · linarith only [sz,sl,mul_le_mul_of_nonneg_right qb ln,step]
    · linarith only [mul_le_mul_of_nonneg_left ls qp.le,step]
    intro j hj
    apply (mul_le_mul_iff_left₀ pos).mp
    rw [mul_right_comm (q^2*(1-z)/(1-q*z)) E, div_mul_cancel₀ _ pos.ne']
    have base := mul_le_mul_of_nonneg_left (grid j hj) (mul_nonneg (sq_nonneg q) z1.le)
    have tight : (q^2*(1-z)/(1-q*z)*L)*(1-q*z)=q^2*(1-z)*L := by
      rw [mul_right_comm, div_mul_cancel₀ _ pos.ne']
    rcases hj.eq_or_lt with eq|sm
    · subst j
      linarith only [base,tight]
    have gt : z ≤ (R.card:ℝ)*z-(j:ℝ)*z := by
      have m : (j:ℝ)+1 ≤ R.card := by exact_mod_cast (show j+1 ≤ R.card from sm)
      linarith only [mul_le_mul_of_nonneg_right m zp.le]
    have gap : 0 ≤ (1-z)*L-z*((j:ℝ)*z) := by
      linarith only [grid j hj,en,mul_le_mul_of_nonneg_right gt ln,
        mul_le_mul_of_nonneg_right gt (show 0 ≤ (j:ℝ)*z by positivity)]
    have corr := mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) (sub_nonneg.mpr qb))
      (zp.le.trans gt)) gap
    have ident := congrArg (fun a : ℝ => (1-(R.card:ℝ)*(q*z)+(j:ℝ)*(q*z))*a) tight
    linarith only [base,corr,ident]

end
end ColoringDiff

open ColoringDiff ColoringProjection Finset in
theorem coloring_profile_projection_sharp_scale {n : ℕ} {F : Finset (Finset (Fin n))}
    {z E q : ℝ} (zp : 0 < z) (zl : z < 1) (bd : Budget z F E) (qp : 0 < q) (qb : q ≤ 1) :
    let w := q^2*(1-z)/(1-q*z)
    Budget (q*z) F (w*E) ∧
      ∀ W, Rec F (q*z) W → ∀ G O, let m := charge F W (q*z) G O / w; m = 0 ∨ z^2 ≤ (1-z)*m := by
  intro w
  have qz : q*z < 1 := by linarith only [mul_le_mul_of_nonneg_right qb zp.le,zl]
  have den := sub_pos.mpr qz
  have wp : 0 < w := div_pos (mul_pos (pow_pos qp _) (sub_pos.mpr zl)) den
  have bud := sharp_budget zp zl bd qp qb
  refine ⟨bud,?_⟩
  intro W r G O m
  obtain h|h := charge_floor (mul_pos qp zp) qz r
    (fun A => (safe_budget (mul_pos qp zp) qz bud W r A).1) G O
  · left
    exact div_eq_zero_iff.mpr (Or.inl h)
  right
  unfold m
  rw [← mul_div_assoc]
  apply (le_div_iff₀ wp).mpr
  unfold w
  rw [← mul_div_assoc]
  apply (div_le_iff₀ den).mpr
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr zl.le)]
