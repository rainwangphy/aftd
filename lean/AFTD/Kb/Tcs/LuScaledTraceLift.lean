import AFTD.Prelude
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.LuTransferAppend
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuSignedTraceGirth
import AFTD.Kb.Tcs.LuTraceGirth
import AFTD.Kb.Tcs.LuTraceProductPrimePowers
import AFTD.Kb.Tcs.LuMixedPowerWord

/-!
# lu_scaled_trace_lift

Topic: graphs   Node: 84328a33f1b9

Provenance: helper lemma. Helper for OP-3475, arXiv:2612.15984, Conjecture 1. Polynomial formulation of the walk recurrence.

In odd prime characteristic p let w be a nonempty word of nonzero field elements and d a nonzero scalar. Suppose X to the length of w divides the sum of the first diagonal entry of lu_transfer w and d times the second. For every natural s there is such a word with length multiplied by p^s and the same d.
-/

namespace LUCount
open Polynomial LUCurve
variable {F : Type} [Field F]

lemma square_word (w : List F) (d : F) (hd : d ≠ 0) (hz : ∀ a ∈ w, a ≠ 0)
    (hw : 0 < w.length) (ht : X^w.length ∣ lu_transfer w 0 0 + C d * lu_transfer w 1 1) :
    ∃ (u : List F) (r : F[X]), u.length = 2*w.length ∧ (∀ x ∈ u, x ≠ 0) ∧ IsUnit r ∧
      (lu_transfer w * D d)^2 = r • lu_transfer u := by
  have aux : ∃ (v : List F) (r : F[X]), v.length = w.length ∧ (∀ x ∈ v, x ≠ 0) ∧ IsUnit r ∧
      r • lu_transfer v = D d * lu_transfer w * D d := by
    rcases Nat.even_or_odd w.length with he|ho
    · obtain ⟨h0,h1⟩ := LUJac.zero_diag w he
      have h := X_pow_dvd_iff.mp ht 0 hw
      rw [coeff_zero_eq_eval_zero,eval_add,eval_mul,eval_C,h0,h1,mul_one] at h
      have hd' : d = -1 := by linear_combination h
      have he' : D d = LUWalk.twist F[X] := by simp [D,hd',LUWalk.twist]
      refine ⟨w.map Neg.neg,1,List.length_map _,?_,isUnit_one,?_⟩
      · intro a ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        exact neg_ne_zero.mpr (hz b hb)
      · rw [LUWalk.neg_transfer,he.neg_one_pow,one_smul,one_smul,he']
    obtain ⟨v,hl,hn,hv⟩ := odd_twist w d hd hz ho
    exact ⟨v,C d,hl,hn,(isUnit_iff_ne_zero.mpr hd).map C,hv⟩
  obtain ⟨v,r,hl,hn,hr,hv⟩ := aux
  refine ⟨v++w,r,by simp [hl,two_mul],fun x hx => (List.mem_append.mp hx).elim (hn x) (hz x),hr,?_⟩
  rw [lu_transfer_append,← Matrix.mul_smul,hv,pow_two]
  simp only [Matrix.mul_assoc]
end LUCount

open Polynomial LUCurve in
theorem lu_scaled_trace_lift {F : Type} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (hp : p ≠ 2) (w : List F) (d : F) (hd : d ≠ 0) (hz : ∀ a ∈ w, a ≠ 0)
    (hw : 0 < w.length) (ht : X^w.length ∣ lu_transfer w 0 0 + C d * lu_transfer w 1 1)
    (s : ℕ) :
    ∃ u : List F, u.length = w.length*p^s ∧ (∀ x ∈ u, x ≠ 0) ∧
      X^u.length ∣ lu_transfer u 0 0 + C d * lu_transfer u 1 1 := by
  obtain ⟨v,r,hv,hzv,hr,he⟩ := LUCount.square_word w d hd hz hw ht
  obtain ⟨m,hm⟩ := (show Odd (p^s) from ((Fact.out : p.Prime).odd_of_ne_two hp).pow)
  let u := w ++ (List.replicate m v).flatten
  obtain ⟨hl,hn⟩ := LUWalk.replicate_info v hzv m
  have hu : u.length = w.length*p^s := by
    rw [show u = _ from rfl,List.length_append,hl,hv,hm];ring
  refine ⟨u,hu,fun x hx => (List.mem_append.mp hx).elim (hz x) (hn x),?_⟩
  let M := lu_transfer w * D d
  have hh : M^(p^s) = r^m • (lu_transfer u * D d) := by
    rw [hm,pow_succ,pow_mul,show M^2=_ from he,_root_.smul_pow,Matrix.smul_mul]
    unfold u
    rw [lu_transfer_append,LUWalk.repeat_word,Matrix.mul_assoc]
  have hm' : X^w.length ∣ M.trace := by
    simpa [M,D,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using ht
  have ht' := pow_dvd_pow_of_dvd hm' (p^s)
  rw [← pow_mul,← hu,← LUWalk.frob_trace p,hh,Matrix.trace_smul,smul_eq_mul,
    (hr.pow m).dvd_mul_left] at ht'
  simpa [D,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,mul_comm] using ht'
