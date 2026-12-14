import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuShiftSurvivalIff
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuGirthFactorCriterion

/-!
# lu_shift_quadratic_extension_obstruction

Topic: graphs   Node: 8b5895586a12

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over ZMod 5, for n=7 and K=−1, B=X^4+3 and P=4X^3+3X are a state of first degree four with first degree six at times one through four. For every pair a,c of field elements, D=B(X^2−a) and Z=P+cXB cannot both form a state and have first degree six at all times zero through four.
-/

namespace LUGap
open Polynomial LUShift
noncomputable section
local instance luGapPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev R5 := ZMod 5

lemma hop {B P D Q : R5[X]} {c : R5} (hc : c ≠ 0) (hm : B.Monic)
    (hd : D.Monic) (hs : Q.degree < D.degree)
    (he : N 7 (-1:ZMod 5) P = B * (D * C c)) (hsub : X^7-P=D*X+Q) :
    shift 7 (-1:ZMod 5) (B,P)=(D,Q) := by
  have hq : N 7 (-1:ZMod 5) P / B = D*C c := (LUFrac.div_unique hm.ne_zero
    (show N 7 (-1:ZMod 5) P=B*(D*C c)+0 by rw [he,add_zero])
    (by rw [degree_zero];exact bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr hm.ne_zero))).1
  have eq : factor 7 (-1:ZMod 5) B P = D := by
    rw [LUShift.factor,hq,leadingCoeff_mul,leadingCoeff_C,hd.leadingCoeff,one_mul,
      mul_assoc,←map_mul,mul_inv_cancel₀ hc,map_one,mul_one]
  simp only [shift,eq,(LUFrac.div_unique hd.ne_zero hsub hs).2]

lemma expand_test {a c : R5} (h : X^2-C a ∣
    N 7 (-1:ZMod 5) (4*X^3+3*X+C c*X*(X^4+3))) :
    (a=2 ∧ c=0) ∨ (a=2 ∧ c=3) ∨ (a=1 ∧ c=4) := by
  let Y : R5[X] := 4*X+3+C c*(X^2+3)
  let R : R5[X] := X*Y*(X^3-Y)+1
  have eq : expand R5 2 R = N 7 (-1:ZMod 5) (4*X^3+3*X+C c*X*(X^4+3)) := by
    simp only [R,Y,N,map_add,map_mul,map_sub,map_one,map_neg,map_pow,map_ofNat,expand_X,expand_C]
    ring
  have dv : X-C a ∣ R := LUCount.dvd_down (A:=X^2-C a) (X_sub_C_ne_zero a)
    (by rw [natDegree_X_sub_C,natDegree_X_pow_sub_C];omega)
    (by rw [map_sub,expand_X,expand_C]) (by rwa [eq])
  have ht : ∀ a c : R5, a*(4*a+3+c*(a^2+3))*(a^3-(4*a+3+c*(a^2+3)))+1=0 →
      (a=2 ∧ c=0) ∨ (a=2 ∧ c=3) ∨ (a=1 ∧ c=4) := by decide +kernel
  apply ht
  simpa [IsRoot.def,R,Y] using (dvd_iff_isRoot.mp dv)

end
end LUGap

open Polynomial LUShift in
attribute [local instance] LUGap.luGapPrimeFive in
set_option maxHeartbeats 2200000 in
theorem lu_shift_quadratic_extension_obstruction :
    let B : (ZMod 5)[X] := X^4+3
    let P : (ZMod 5)[X] := 4*X^3+3*X
    State 7 (-1:ZMod 5) B P ∧ B.natDegree=4 ∧
    (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ((shift 7 (-1:ZMod 5))^[i] (B,P)).1.natDegree=6) ∧
    ∀ a c : ZMod 5, let D : (ZMod 5)[X] := B*(X^2-C a)
                    let Z : (ZMod 5)[X] := P+C c*X*B
                    ¬ (State 7 (-1:ZMod 5) D Z ∧
                      ∀ i ≤ 4, ((shift 7 (-1:ZMod 5))^[i] (D,Z)).1.natDegree=6) := by
  intro B P
  have hb : B.Monic := by unfold B;apply monic_X_pow_add;compute_degree!
  have hb' : B.natDegree=4 := by unfold B;compute_degree!
  have hp : P.degree < B.degree := by
    rw [degree_eq_natDegree hb.ne_zero,hb'];unfold P;compute_degree!
  let b1 : (ZMod 5)[X] := X^6+(2*X^4+3*X^2+3)
  let b2 : (ZMod 5)[X] := X^6+(X^4+2*X^2+4)
  let b3 : (ZMod 5)[X] := X^6+(3*X^4+2*X^2+4)
  let b4 : (ZMod 5)[X] := X^6+(4*X^4+4*X^2+4)
  let p1 : (ZMod 5)[X] := 3*X^5+3*X^3+4*X
  let p2 : (ZMod 5)[X] := X^5+2*X
  let p3 : (ZMod 5)[X] := X^5+3*X^3+4*X
  let p4 : (ZMod 5)[X] := 3*X^3+2*X
  have five : (5 : (ZMod 5)[X])=0 := by
    simpa only [map_ofNat,map_zero] using congrArg (C : ZMod 5 →+* (ZMod 5)[X]) (show (5:ZMod 5)=0 by decide)
  have m1 : b1.Monic := by unfold b1;apply monic_X_pow_add;compute_degree!
  have d1 : b1.natDegree=6 := by unfold b1;compute_degree!
  have eq1 : N 7 (-1:ZMod 5) P = B*(b1*C 4) := by
    simp only [N,P,B,b1,map_neg,map_one,map_ofNat]
    linear_combination (-X^8 - 8*X^6 - 12*X^4 - 9*X^2 - 7)*five
  have step1 : shift 7 (-1:ZMod 5) (B,P)=(b1,p1) := by
    refine LUGap.hop (by decide : (4:ZMod 5) ≠ 0) hb m1 ?_ eq1 ?_
    · rw [degree_eq_natDegree m1.ne_zero,d1];unfold p1;compute_degree!
    · unfold P b1 p1
      linear_combination (-X^5 - 2*X^3 - 2*X)*five
  have m2 : b2.Monic := by unfold b2;apply monic_X_pow_add;compute_degree!
  have d2 : b2.natDegree=6 := by unfold b2;compute_degree!
  have eq2 : N 7 (-1:ZMod 5) p1 = b1*(b2*C 3) := by
    simp only [N,p1,b1,b2,map_neg,map_one,map_ofNat]
    linear_combination (-3*X^10 - 7*X^8 - 15*X^6 - 15*X^4 - 14*X^2 - 7)*five
  have step2 : shift 7 (-1:ZMod 5) (b1,p1)=(b2,p2) := by
    refine LUGap.hop (by decide : (3:ZMod 5) ≠ 0) m1 m2 ?_ eq2 ?_
    · rw [degree_eq_natDegree m2.ne_zero,d2];unfold p2;compute_degree!
    · unfold p1 b2 p2
      linear_combination (-X^5 - X^3 - 2*X)*five
  have m3 : b3.Monic := by unfold b3;apply monic_X_pow_add;compute_degree!
  have d3 : b3.natDegree=6 := by unfold b3;compute_degree!
  have eq3 : N 7 (-1:ZMod 5) p2 = b2*(b3*C 1) := by
    simp only [N,p2,b2,b3,map_neg,map_one,map_ofNat]
    linear_combination (-X^10 - X^8 - 4*X^6 - 4*X^4 - 4*X^2 - 3)*five
  have step3 : shift 7 (-1:ZMod 5) (b2,p2)=(b3,p3) := by
    refine LUGap.hop (by decide : (1:ZMod 5) ≠ 0) m2 m3 ?_ eq3 ?_
    · rw [degree_eq_natDegree m3.ne_zero,d3];unfold p3;compute_degree!
    · unfold p2 b3 p3
      linear_combination (-X^5 - X^3 - 2*X)*five
  have m4 : b4.Monic := by unfold b4;apply monic_X_pow_add;compute_degree!
  have d4 : b4.natDegree=6 := by unfold b4;compute_degree!
  have eq4 : N 7 (-1:ZMod 5) p3 = b3*(b4*C 1) := by
    simp only [N,p3,b3,b4,map_neg,map_one,map_ofNat]
    linear_combination (-X^10 - 4*X^8 - 9*X^6 - 12*X^4 - 8*X^2 - 3)*five
  have step4 : shift 7 (-1:ZMod 5) (b3,p3)=(b4,p4) := by
    refine LUGap.hop (by decide : (1:ZMod 5) ≠ 0) m3 m4 ?_ eq4 ?_
    · rw [degree_eq_natDegree m4.ne_zero,d4];unfold p4;compute_degree!
    · unfold p3 b4 p4
      linear_combination (-X^5 - 2*X^3 - 2*X)*five
  refine ⟨⟨hb,by omega,by omega,hp,?_,?_,⟨_,eq1⟩⟩,hb',?_,?_⟩
  · simp [Sign,B] <;> ring
  · simp [Sign,P] <;> ring
  · intro i hi hle
    interval_cases i <;>
      simp only [show (4:ℕ)=Nat.succ 3 from rfl,show (3:ℕ)=Nat.succ 2 from rfl,show (2:ℕ)=Nat.succ 1 from rfl, Function.iterate_succ_apply',Function.iterate_zero_apply,step1,step2,step3,step4,
        d1,d2,d3,d4]
  · intro a c D Z
    rintro ⟨h,run⟩
    have hk : (-1:ZMod 5) ≠ 0 := by decide
    have ok := (lu_shift_survival_iff (by decide : (2:ZMod 5) ≠ 0) (by decide) hk h
      (run 0 (by decide)) (show 4 ≤ 7-2 by decide)).mp run
    apply ok
    have dv : X^2-C a ∣ N 7 (-1:ZMod 5) Z := dvd_trans (dvd_mul_left _ B) h.divides
    unfold D Z B P
    rcases LUGap.expand_test dv with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨4*X^3+3*X,1,?_,one_ne_zero,by simp,?_,by simp⟩
      · intro hh
        have := congrArg (fun r : (ZMod 5)[X] => r.eval 1) hh
        norm_num at this <;> reduce_mod_char at this
        exact (by decide : (2:ZMod 5) ≠ 0) this
      · have : (4*X^3+3*X : (ZMod 5)[X]).natDegree ≤ 3 := by compute_degree!
        rw [natDegree_one];omega
    · refine ⟨3*X^2+3,X,?_,X_ne_zero,⟨2,?_⟩,?_,by simp⟩
      · intro hh
        have := congrArg (fun r : (ZMod 5)[X] => r.eval 0) hh
        norm_num at this <;> reduce_mod_char at this
        exact (by decide : (3:ZMod 5) ≠ 0) this
      · rw [map_ofNat,map_ofNat]
        linear_combination (-X^6 - 3*X^2 + 3)*five
      · have : (3*X^2+3 : (ZMod 5)[X]).natDegree ≤ 2 := by compute_degree!
        rw [natDegree_X];omega
    · refine ⟨2*X,X^2+3,mul_ne_zero (by simpa only [map_ofNat] using C_ne_zero.mpr (by decide : (2:ZMod 5) ≠ 0)) X_ne_zero,?_,⟨X,?_⟩,?_,?_⟩
      · exact (monic_X_pow_add (show (3:(ZMod 5)[X]).degree < (2:ℕ) by compute_degree!)).ne_zero
      · rw [map_one,map_ofNat]
        linear_combination (-X^7 - 3*X^5 - 6*X^3 - 8*X)*five
      · have ha : (2*X : (ZMod 5)[X]).natDegree ≤ 1 := by compute_degree!
        have hb : (X^2+3 : (ZMod 5)[X]).natDegree ≤ 2 := by compute_degree!
        omega
      · have hb : (X^2+3 : (ZMod 5)[X]).natDegree ≤ 2 := by compute_degree!
        omega
