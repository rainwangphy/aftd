import AFTD.Prelude
import AFTD.Kb.Tcs.LuBridgeCompletionTest
import AFTD.Kb.Tcs.LuGirthCentralBridgeIff
import AFTD.Kb.Tcs.LuRunFromCode
import AFTD.Kb.Tcs.LuRootBinaryPacking
import AFTD.Kb.Tcs.LuPrescribedRootWindow
import AFTD.Kb.Tcs.LuRootInverseResidues
import AFTD.Kb.Tcs.LuTwoSplitPrimeCodes
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.Tcs.LuSplitPrimeSupply
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuShiftFromCoefficientWindow
import AFTD.Kb.Tcs.LuPivotNormCofactorTest
import AFTD.Kb.Tcs.LuPivotNormRecords
import AFTD.Kb.Tcs.LuPivotNormResidue
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData
import AFTD.Kb.Tcs.LuGirthLinearCoprime
import AFTD.Kb.Tcs.LuQuadraticSieveData
import AFTD.Kb.Tcs.LuSeparatedTailCollision
import AFTD.Kb.Tcs.LuPooledPrefixBalance
import AFTD.Kb.Tcs.G

/-!
# lu_bridge_prescribed_first

Topic: graphs   Node: 02033dd33980

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Prescribing both leading coefficient windows over a fixed field. Experiments 63698, 63708, 63812. See lu_many_paired_prime_runs, lu_split_prime_supply, lu_prescribed_root_window.

In odd characteristic fix nonzero K and write n=2m+1. Assume j≥2, 0<2s≤jt, 32tj+2<m, q^⌊j/2⌋≥100n and 8nq^(2s)<2^(2t). There is a single monic degree-m Q with this property. At every cut m=k+1+e with 2(k+1)+b≤2s, every monic degree-k g and every passing history A/(Xg) of length 2k+1 extend to all four identities of LUGlue.system, with the top b+1 coefficients of the degree-e f arbitrarily prescribed subject to nonzero leading coefficient. The forward history passes through 2k+2 and the only remaining test for the two histories through m−1 is the complementary history for B/f through 2(e−1).
-/

namespace LUGlue
open LUCover Finset Polynomial LUCount LUPoly LUMark Classical LUCurve
variable {F : Type} [Field F] [Fintype F] {K : F} {n j t s : ℕ}

lemma cover (h2 : (2:F)≠0) (hk : K≠0) (hj : 2 ≤ j) (hs : 0<s)
    (len : 2*s ≤ j*t) (cap : 32*t*j+2 < n/2) (field : 100*n ≤ Nat.card F^(j/2))
    (room : 8*n*Nat.card F^(2*s) < 2^(2*t)) :
    ∃ D : F[X], D.Monic ∧ D.natDegree=n/2 ∧
      ∀ L : F[X], ∃ Y : F[X], D ∣ H n K Y ∧ Low (Y-L) (n/2-2*s) := by
  obtain ⟨W,hw,dist⟩ := lu_root_binary_packing t
  have ht : 1 ≤ t := by by_contra! z;rw [show t=0 by omega,mul_zero] at len;omega
  have lt : j ≤ t*j := by simpa using Nat.mul_le_mul_right j ht
  have a : 2*(8*t)*j ≤ n := by
    rw [show 2*(8*t)*j=16*(t*j) by ring]
    rw [Nat.mul_assoc] at cap
    omega
  rw [Nat.mul_assoc] at cap
  obtain ⟨p,inj,hp⟩ := abundant h2 hk hj (show j ≤ n by omega) field a
  let P := (∏ i, p false i) * ∏ i, p true i
  have pr (e i) := mem_primes.mp (hp e i).1
  have mon (e) : (∏ i, p e i).Monic := monic_prod_of_monic _ _ (fun i _ => (pr e i).1)
  have pm : P.Monic := (mon false).mul (mon true)
  have deg (e) : (∏ i, p e i).natDegree=8*t*j := by
    rw [natDegree_prod_of_monic _ _ (fun i _ => (pr e i).1),
      sum_congr rfl (g:=fun _ => j) (fun i _ => (pr e i).2.2),
      sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
  have d : P.natDegree=16*t*j := by
    unfold P
    rw [natDegree_mul (mon false).ne_zero (mon true).ne_zero,deg,deg]
    ring
  rw [Nat.mul_comm j t] at len
  rw [Nat.mul_assoc] at d
  let m := n/2-P.natDegree
  have dm : P.natDegree < m := by unfold m;omega
  have jm : j ≤ m := by omega
  have mn : m ≤ n := by unfold m;omega
  obtain ⟨S,hsub,hc,hsol⟩ := lu_root_inverse_residues (K:=K) (n:=n) pm.ne_zero dm
  obtain ⟨a,b,ha,hb,hh⟩ := lu_two_split_prime_codes p inj hp W
    (fun x hx y hy ne => (show 2*s≤j*t by rw [Nat.mul_comm j t]; exact len).trans (Nat.mul_le_mul_left j (dist x hx y hy ne)))
  have g := many_good h2 hk hj jm mn field
  obtain ⟨Q,mq,eq',h⟩ := lu_prescribed_root_window pm.ne_zero (by omega : 2*s ≤ P.natDegree)
    S hsub W a b ha hb hh hsol (enough Nat.card_pos dm.le mn g hc hw room)
  have sz : Q.natDegree+P.natDegree=n/2 := by unfold m at *;omega
  have qp := mq.mul pm
  have degD : (Q*P).natDegree=n/2 := by rw [natDegree_mul mq.ne_zero pm.ne_zero];omega
  refine ⟨Q*P,qp,degD,?_⟩
  intro L
  have bound : (L%(Q*P)).degree < ↑(m+P.natDegree) := by
    rw [show m+P.natDegree=n/2 by omega,←degD,←degree_eq_natDegree qp.ne_zero]
    exact degree_mod_lt L qp.ne_zero
  obtain ⟨Y,hY,y⟩ := h _ bound
  obtain ⟨J,e⟩ := LUPoly.rem L (Q*P)
  refine ⟨Y+Q*P*J, H_dvd ((mem_sol qp.ne_zero).mp hY).2 ⟨J,by ring⟩,?_⟩
  rw [show Y+Q*P*J-L=Y-L%(Q*P) by linear_combination -e]
  rw [show m+(P.natDegree-2*s)=n/2-2*s by omega] at y
  exact (degree_lt_iff_coeff_zero ..).mp y

end LUGlue

namespace LUGlue
open Polynomial LUPivotNorm LUGap LUCurve LUCount LUPoly LUHeads
variable {F : Type} [Field F] [Fintype F] {Q W A N : F[X]} {K : F} {m s d e b : ℕ}

lemma force (mQ : Q.Monic) (len : d+e=m)
    (space : 2*d+b≤2*s) (room : 2*s≤ m)
    (hits : ∀ L : F[X], ∃ Y : F[X], Q ∣ H (2*m+1) K Y ∧ Low (Y-L) (m-2*s))
    (wd : W.natDegree=d) (wn : W≠0) (A : F[X]) (hn : N.degree=↑e) :
    ∃ U f : F[X], f.degree=↑e ∧ Low (f-N) (e-b) ∧ W*U-f=Q*A ∧ Q ∣ X*U*(X^m-U)-C K := by
  obtain ⟨L,h⟩ := LUPoly.rem (Q*A+N) W
  have lo : Low ((Q*A+N)%W) d := by
    apply (degree_lt_iff_coeff_zero ..).mp
    rw [←wd,←degree_eq_natDegree wn]
    exact degree_mod_lt _ wn
  obtain ⟨U,u,hu⟩ := hits L
  rw [H,show (2*m+1)%2=1 by omega,show (2*m+1)/2=m by omega,pow_one] at u
  let f := W*U-Q*A
  have hf : Low (f-N) (e-b) := by
    rw [show f-N=W*(U-L)-(Q*A+N)%W by unfold f;linear_combination -h]
    exact sub_low ((LUCover.mul_low wd.le hu).mono (by omega)) (lo.mono (by omega))
  have fd : f.degree=↑e := by
    have h0 : (f-N).degree<N.degree := by
      rw [hn]
      exact (degree_lt_iff_coeff_zero ..).mpr (hf.mono (by omega))
    calc
      f.degree = ((f-N)+N).degree := by rw [sub_add_cancel]
      _ = N.degree := degree_add_eq_right_of_degree_lt h0
      _ = ↑e := hn
  exact ⟨U,f,fd,hf,by unfold f;ring,u⟩

end LUGlue

open Polynomial LUGlue LUPivotNorm LUCurve LUCount in
theorem lu_bridge_prescribed_first {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    {K : F} (hk : K≠0) {m j t s : ℕ} (hj : 2 ≤ j) (hs : 0<s)
    (len : 2*s ≤ j*t) (cap : 32*t*j+2 < m) (field : 100*(2*m+1) ≤ Nat.card F^(j/2))
    (room : 8*(2*m+1)*Nat.card F^(2*s) < 2^(2*t)) :
    ∃ Q : F[X], Q.Monic ∧ Q.natDegree=m ∧
      ∀ (k e b : ℕ), k+1+e=m → 2*(k+1)+b≤2*s → ∀ p A N : F[X],
        Low p k → history (2*k+1) (X*(X^k+p)) A → N.degree=↑e →
        ∃ f B E T R S : F[X], f.degree=↑e ∧ Low (f-N) (e-b) ∧
          system X 1 f (X^k+p) (C K) (X^m) Q A B E T R S ∧
          history (2*k+2) Q (f*R+A*T) ∧
          (prior m (m-1) Q (f*R+A*T) ↔ history (2*(e-1)) f B) := by
  have half : (2*m+1)/2=m := by omega
  obtain ⟨Q,q,d,h⟩ := cover (n:=2*m+1) h2 hk hj hs len (by omega) field room
  rw [half] at d h
  have l : Q.degree=↑m := by rw [degree_eq_natDegree q.ne_zero,d]
  refine ⟨Q,q,d,?_⟩
  intro k e b sum space p A N hp a hn
  rw [Nat.mul_assoc] at cap
  rw [Nat.mul_comm j t] at len
  have wd : (X*(X^k+p)).natDegree=k+1 := by
    rw [natDegree_mul X_ne_zero (mon hp).1.ne_zero,natDegree_X,(mon hp).2,Nat.add_comm]
  have wn := mul_ne_zero X_ne_zero (mon hp).1.ne_zero
  obtain ⟨U,f,fd,hf,eq,root⟩ := force q sum space (by omega) h wd wn A hn
  have co : IsCoprime (X*(X^k+p)) A :=
    numerator_unit wn wd (by rw [show k+1=(2*k+1+1)/2 by omega];exact a.1)
  obtain ⟨B,E,T,R,S,sys,u,_⟩ := extract (x:=X) (y:=1) (by rw [one_mul];exact co)
    (mon hp).1.ne_zero eq (K:=C K) (L:=X^m) (by rw [mul_one];exact root)
  have lo : Low f (e+1) := (degree_lt_iff_coeff_zero ..).mp (by rw [fd];exact_mod_cast Nat.lt_succ_self e)
  have top : f.coeff e ≠ 0 := by
    rw [←natDegree_eq_of_degree_eq_some fd]
    exact leadingCoeff_ne_zero.mpr (by intro h;rw [h,degree_zero] at fd;simpa using fd)
  refine ⟨f,B,E,T,R,S,fd,hf,sys,?_,(lu_bridge_completion_test hk sum (by omega) hp fd l sys a).2⟩
  rw [←u]
  exact middle l sum hp lo top eq a
