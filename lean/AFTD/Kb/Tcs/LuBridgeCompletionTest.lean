import AFTD.Prelude
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuSplitReversal
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuParitySplitIff
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# lu_bridge_completion_test

Topic: graphs   Node: 17f22132754c

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

At odd half-length 2m+1 cut at any k with m=k+1+e, e positive. Write g=X^k+p with deg p<k. Let f have degree e and Q degree m. Given the four bridge identities for x=X, y=1, K nonzero, and a passing history of length 2k+1 for A/(Xg), set U=fR+AT. Then Q divides XU(X^m−U)−K. The two histories at Q through m−1 pass precisely if B/f passes through 2(e−1).
-/

set_option maxHeartbeats 3200000
namespace LUGlue
open Polynomial LUPivotNorm LUCurve LUGap LUCount LUPoly LUHeads LUMark
variable {F : Type} [Field F] [Fintype F] {Q f p A B U : F[X]} {K : F} {k m e : ℕ}

lemma uneven (hk : K≠0) (qd : Q.natDegree=m) (qn : Q≠0)
    (h : Q ∣ X*U*(X^m-U)-C K) (len : k+1+e=m) (he : 0<e) :
    prior m (m-1) Q U ↔
      history (2*k+2) Q U ∧ history (2*(e-1)) Q (X^m-U) := by
  rw [←cut_test (by omega) hk qd qn h]
  have v : Q ∣ U*(X*(X^m-U))-C K := by convert h using 1;ring
  have a := lu_split_reversal hk v (r:=k+1) (s:=e-1) (by omega) (by omega) (by omega)
  have b := lu_split_reversal hk h (r:=k+1) (s:=e-1) (by omega) (by omega) (by omega)
  have c : LUCount.c (2*m+1)=0 := by unfold LUCount.c;omega
  have l : (2*m+1)%2=1 := by omega
  unfold pack
  simp only [c,l,lu_parity_split_iff (show 1+0=1 from rfl) qn,pow_zero,one_mul,pow_one,
    show (2*m+1-1+1)/2=m by omega,show (2*m+1-1)/2=m by omega]
  rw [qd] at a b
  unfold history
  rw [a,b,show (2*k+2+1)/2=k+1 by omega,show (2*k+2)/2=k+1 by omega,
    show (2*(e-1)+1)/2=e-1 by omega,show 2*(e-1)/2=e-1 by omega]
  tauto

lemma middle (l : Q.degree=↑m) (len : k+1+e=m)
    (hp : Low p k) (hf : Low f (e+1)) (top : f.coeff e≠0)
    (eq : X*(X^k+p)*U-f=Q*A) (a : history (2*k+1) (X*(X^k+p)) A) :
    history (2*k+2) Q U := by
  have g := mon hp
  have hd : (X*(X^k+p)).degree=↑(k+1) := by
    rw [degree_eq_natDegree (mul_ne_zero X_ne_zero g.1.ne_zero),
      natDegree_mul X_ne_zero g.1.ne_zero,natDegree_X,g.2,Nat.add_comm]
  have pre : history (2*k+1) Q U := by
    apply (same_history l hd (by omega) (by omega) ?_).mpr a
    rw [show X*(X^k+p)*U-A*Q=f by linear_combination eq,show m+(k+1)-(2*k+1)=e+1 by omega]
    exact hf
  rw [show 2*k+2=2*k+1+1 by omega,step pre]
  have h := LUPivotNorm.shift pre
  rw [show (2*k+1)%2=1 by omega,pow_one,show (2*k+1)/2=k by omega] at h ⊢
  apply (LUHeads.extension h (show e+1+k=Q.natDegree by rw [natDegree_eq_of_degree_eq_some l];omega)
    hf hp ⟨-A,by linear_combination -eq⟩).mpr top

lemma back (l : Q.degree=↑m) (len : k+1+e=m) (he : 0<e)
    (hp : Low p k) (hf : f.degree=↑e)
    (eq : f*(X^m-U)-C K*(X^k+p)=Q*B) :
    history (2*(e-1)) Q (X^m-U) ↔ history (2*(e-1)) f B := by
  apply same_history l hf (by omega) (by omega)
  rw [show f*(X^m-U)-B*Q=C K*(X^k+p) by linear_combination eq]
  apply low_of_deg
  apply natDegree_mul_le.trans_lt
  rw [natDegree_C,(mon hp).2]
  omega

lemma finish (hk : K≠0) (l : Q.degree=↑m) (len : k+1+e=m) (he : 0<e)
    (hp : Low p k) (hf : f.degree=↑e)
    (eq : X*(X^k+p)*U-f=Q*A) (op : f*(X^m-U)-C K*(X^k+p)=Q*B)
    (a : history (2*k+1) (X*(X^k+p)) A) (root : Q ∣ X*U*(X^m-U)-C K) :
    prior m (m-1) Q U ↔ history (2*(e-1)) f B := by
  have qn : Q≠0 := by intro h;rw [h,degree_zero] at l;simpa using l
  have lo : Low f (e+1) := (degree_lt_iff_coeff_zero ..).mp (by rw [hf];exact_mod_cast Nat.lt_succ_self e)
  have top : f.coeff e ≠ 0 := by
    rw [←natDegree_eq_of_degree_eq_some hf]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,degree_zero] at hf;simpa using hf)
  rw [uneven hk (natDegree_eq_of_degree_eq_some l) qn root len he,
    and_iff_right (middle l len hp lo top eq a),back l len he hp hf op]

end LUGlue

open Polynomial LUGlue LUPivotNorm LUCurve in
theorem lu_bridge_completion_test {F : Type} [Field F] [Fintype F]
    {K : F} (hk : K≠0) {k e m : ℕ} (len : k+1+e=m) (he : 0<e)
    {p f Q A B E T R S : F[X]} (hp : Low p k) (hf : f.degree=↑e)
    (l : Q.degree=↑m)
    (s : system X 1 f (X^k+p) (C K) (X^m) Q A B E T R S)
    (a : history (2*k+1) (X*(X^k+p)) A) :
    let U := f*R+A*T
    Q ∣ X*U*(X^m-U)-C K ∧ (prior m (m-1) Q U ↔ history (2*(e-1)) f B) := by
  obtain ⟨eq,op,h,_⟩ := rebuild s
  rw [one_mul] at op
  rw [mul_one] at h
  exact ⟨⟨_,h⟩,finish hk l len he hp hf eq op a ⟨_,h⟩⟩
