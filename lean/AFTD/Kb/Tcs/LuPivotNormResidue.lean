import AFTD.Prelude
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuShiftFree
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.G

/-!
# lu_pivot_norm_residue

Topic: graphs   Node: 2c53568206f1

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Paired split tests at fixed field size. AFTD experiments 62985.

Suppose WU−QA=f with deg Q=m, deg W=⌈r/2⌉, r≤m and deg f<m−⌊r/2⌋. Let T have degree m and deg(T−Q)<m−r. The first r paired tests at U and X^m−U modulo Q are equivalent to the first r tests on each of A/W and X^m/T−A/W. In particular for W=X^(r mod 2) g in the norm parametrization, only the residue A=−f/Q mod W and the leading coefficients of Q are needed to specify the histories.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace LUPivotNorm
open Polynomial LUCount LUPoly Finset Classical LUCurve LUHeads LUGap LUMark LUCover
variable {F : Type} [Field F] {P B G N : F[X]} {r s b d : ℕ}

lemma carry (hb : B.degree=↑b) (hg : G.degree=↑d) (rb : r≤b) (rd : r≤d)
    (pass : splitTest G N r) (err : Low (G*P-N*B) (b+d+1-2*r)) :
    splitTest B P r := by
  have nb := natDegree_eq_of_degree_eq_some hb
  have ng := natDegree_eq_of_degree_eq_some hg
  refine ⟨by omega,?_⟩
  intro a j hj jl f g hf hg' hrel
  obtain ⟨u,hu⟩ := hrel
  let H := G*u+N*g
  have hm : Low H (d-j) := by
    by_cases z : H=0
    · intro i hi; simp [z]
    have eq : B*H=G*f-(G*P-N*B)*g := by
      unfold H
      linear_combination -G*hu
    apply LUShift.quotient_bound hb z eq
    refine (degree_sub_le ..).trans_lt (max_lt ?_ ?_)
    · exact (degree_lt_iff_coeff_zero ..).mpr ((mul_low ng.le hf).mono (by omega))
    · by_cases zz : G*P-N*B=0
      · rw [zz,zero_mul,degree_zero]
        exact WithBot.bot_lt_coe _
      have hh := Nat.lt_sub_iff_add_lt.mp (err.deg zz)
      have hdeg : (G*P-N*B).natDegree ≤ (G*P-N*B).natDegree := le_rfl
      exact (degree_lt_iff_coeff_zero ..).mpr
        ((mul_low hdeg hg').mono (by omega))
  have he := (pass.2 (d-j) j (by omega) jl H g hm hg' ⟨u,by unfold H;ring⟩).2
  rw [he,mul_zero,sub_zero] at hu
  exact ⟨from_low (hf.mono (show a≤b by omega)) hb ⟨u,hu⟩,he⟩

lemma equal_test (hb : B.degree=↑b) (hg : G.degree=↑d) (rb : r≤b) (rd : r≤d)
    (err : Low (G*P-N*B) (b+d+1-2*r)) : splitTest B P r ↔ splitTest G N r := by
  refine ⟨fun k => carry hg hb rd rb k ?_,fun k => carry hb hg rb rd k err⟩
  rw [show B*N-P*G= -(G*P-N*B) by ring,add_comm d b]
  intro i hi
  rw [coeff_neg,err i hi,neg_zero]

lemma same_history (hb : B.degree=↑b) (hg : G.degree=↑d) (rb : (r+1)/2≤b) (rd : (r+1)/2≤d)
    (err : Low (G*P-N*B) (b+d-r)) : history r B P ↔ history r G N := by
  refine and_congr (equal_test hb hg rb rd (err.mono (by omega)))
    (equal_test hb hg (by omega : r/2≤b) (by omega) ?_)
  rw [show G*(X*P)-X*N*B=X*(G*P-N*B) by ring]
  exact (mul_low natDegree_X.le err).mono (by omega)

end LUPivotNorm

open Polynomial LUCurve LUPivotNorm in
theorem lu_pivot_norm_residue {F : Type} [Field F] {Q T W U A f : F[X]} {r m : ℕ}
    (hr : r≤ m) (hq : Q.degree=↑m) (ht : T.degree=↑m)
    (head : Low (T-Q) (m-r)) (hw : W.degree=↑((r+1)/2))
    (hf : Low f (m-r/2)) (eq : W*U-Q*A=f) :
    prior m r Q U ↔ history r W A ∧ history r (T*W) (X^m*W-T*A) := by
  have htw : (T*W).degree=↑(m+(r+1)/2) := by rw [degree_mul,ht,hw,Nat.cast_add]
  refine and_congr (same_history hq hw (by omega) le_rfl ?_)
    (same_history hq htw (by omega) (by omega) ?_)
  · rw [mul_comm A,eq,show m+(r+1)/2-r=m-r/2 by omega]
    exact hf
  · rw [show T*W*(X^m-U)-(X^m*W-T*A)*Q=X^m*W*(T-Q)-T*f by rw [←eq];ring]
    have md : (X^m*W).natDegree≤ m+(r+1)/2 := by
      apply natDegree_mul_le.trans
      rw [natDegree_X_pow,natDegree_eq_of_degree_eq_some hw]
    exact LUHeads.sub_low ((LUCover.mul_low md head).mono (by omega))
      ((LUCover.mul_low (natDegree_eq_of_degree_eq_some ht).le hf).mono (by omega))
