import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeKernelEscape
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductObstruction
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductRank
import AFTD.Kb.Tcs.FlatObservableSpectralRounding
import AFTD.Kb.Tcs.FlatObservableSingleCodeTangentSigns
import AFTD.Kb.Tcs.FlatObservableSingleCodeAdditiveGap
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableKernelVariance
import AFTD.Kb.Tcs.FlatObservableFamilyPurity
import AFTD.Kb.Tcs.FlatObservableSingleCodeSquareRootGap
import AFTD.Kb.Tcs.FlatObservableCompressionColumns
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoCodes
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.FlatObservableScalarCompressionBound
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatObservableProductInterval
import AFTD.Kb.Tcs.FlatObservableProductTestArithmetic
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_observable_single_code_product_span

Topic: quantum   Node: 278c5970e9a7

Provenance: original. Related work: Original, OP-4066. Uses the one-code fourth moment and kernel bias results, and the completed square for the kernel escape estimate. Compare the column count in https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4066/ and the Pauli criterion in https://arxiv.org/abs/2610.36076 Theorem 2.

Let k,r,m be natural numbers with k≥1000000000 and r=k². Suppose A consists of m traceless Hermitian complex r by r matrices satisfying tr(A_i A_j) equal to the Kronecker delta. Suppose c>0 and for every complex column x of length r, the sum of (xᴴ A_i x)² equals c times (xᴴ x)². Let P be a Hermitian idempotent of trace k with each P A_i P a scalar multiple of P. Write J_ij=tr(A_i P A_j), C_l[i,j]=tr(A_l A_i A_j), and F(K)=∑_l C_l K C_l. If m+r+1<k(r+1) then there exist a natural number n and a complex m by m Hermitian idempotent K such that m+k²=kr+1+n, tr K=n, JK=0, and KZ=Z for every complex m by m matrix Z satisfying JZ=0. For every complex m by m Hermitian idempotent S, if SK=K and S F(K)=F(K), then k is at most the complex rank of S.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpan
noncomputable section
open FlatFlux QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign FlatSpill
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {S R T H K L U : Mat m}
  {P B M V X : Mat r}


lemma sides (uh : U.IsHermitian) (f : energy (U*U) ≤ (1/10000:ℝ)^2)
    (zp : S.PosSemidef) :
    -(1/100:ℝ)*S.trace.re ≤ (U*S).trace.re ∧ (U*S).trace.re ≤ 1/100*S.trace.re := by
  have sh : (-(U*U)).IsHermitian := by
    show (-(U*U))ᴴ=_
    rw [conjTranspose_neg,conjTranspose_mul,uh.eq]
  have en : energy (-(U*U)) ≤ (1/10000:ℝ)^2 := by
    simpa only [energy,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg] using f
  have pos := floor_psd_of_energy _ sh _ (by norm_num : (0:ℝ) ≤ 1/10000) en
  rw [add_comm,← sub_eq_add_neg] at pos
  have b := prod_bound zp pos
  rw [trace_mul_comm S] at b
  have q (a : ℝ) :
      0 ≤ (U*U*S).trace.re + 2*a*(U*S).trace.re + a^2*S.trace.re := by
    let X := U + (a:ℂ) • 1
    have xh : Xᴴ=X := by simp [X,uh.eq]
    have t := prod_nonneg (Matrix.posSemidef_conjTranspose_mul_self X) zp
    rw [xh] at t
    simp only [X,Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,
      Matrix.mul_one,trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,
      Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero] at t
    linarith only [t]
  constructor
  · linarith only [q (1/100),b]
  · linarith only [q (-1/100),b]

lemma tiny {g x r y : ℝ}
    (hk : 1000000000 ≤ x) (hr : r=x^2) (hg : 1 ≤ g)
    (gb : g < Real.sqrt x + 6) (fy : y*r ≤ 8*g^2) : y ≤ (1/10000:ℝ)^2 := by
  have xp : 0 < x := by linarith
  have a := Real.sq_sqrt xp.le
  have u : g^2 ≤ 11/10*x := by
    nlinarith only [hg, gb, a, hk, sq_nonneg (Real.sqrt x-120),
      mul_self_le_mul_self (show 0 ≤ g by linarith) gb.le]
  apply le_of_mul_le_mul_right _ (show 0 < r by rw [hr]; positivity)
  linarith only [u,fy,hr,xp,mul_le_mul_of_nonneg_right hk xp.le]

lemma inside (kh : K.IsHermitian) (kk : K*K=K) (sh : S.IsHermitian)
    (ss : S*S=S) (sk : S*K=K) (lp : L.PosSemidef) (lc : (1-L).PosSemidef)
    (sl : S*L=L) :
    (S-K).PosSemidef ∧ (S-K)*(S-K)=S-K ∧ (S-L).PosSemidef := by
  have ks : K*S=K := by
    simpa only [conjTranspose_mul,sh.eq,kh.eq] using congrArg Matrix.conjTranspose sk
  have ls : L*S=L := by
    simpa only [conjTranspose_mul,sh.eq,lp.1.eq] using congrArg Matrix.conjTranspose sl
  have rr : (S-K)*(S-K)=S-K := by
    rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,ss,sk,ks,kk,sub_self,sub_zero]
  refine ⟨projps (sh.sub kh) rr,rr,?_⟩
  simpa only [sh.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,sl,ss,ls]
    using lc.conjTranspose_mul_mul_same S

lemma midpoint (A : Fam r m) (kh : K.IsHermitian) (kk : K*K=K)
    (rp : R.PosSemidef) (rr : R*R=R) (rk : R*K=0)
    (_lp : L.PosSemidef) (sl : (K+R)*L=L) (zl : T.PosSemidef)
    (ep : 0 < e)
    (al : FlatSpill.spread A K=(e:ℂ) • L) (az : FlatSpill.spread A R=(e:ℂ) • T) :
    let H := K+(1/2:ℂ) • R
    let N := L+(1/2:ℂ) • T
    H.IsHermitian ∧ H.trace=K.trace+(1/2:ℂ)*R.trace ∧
    energy H=K.trace.re+R.trace.re/4 ∧
    FlatSpill.spread A H=(e:ℂ) • N ∧ L.trace.re ≤ (H*N).trace.re := by
  have hh : (K+(1/2:ℂ) • R).IsHermitian := by
    change (K+(1/2:ℂ) • R)ᴴ=_
    simp [kh.eq,rp.1.eq]
  have cross : (K*T).trace=(R*L).trace := by
    have b : (K*FlatSpill.spread A R).trace = (R*FlatSpill.spread A K).trace := by
      simp only [FlatSpill.spread,Matrix.mul_sum,trace_sum]
      exact sum_congr rfl fun i _ => by
        simpa only [Matrix.mul_assoc] using
          trace_mul_comm (K*FlatRound.coeff A i) (R*FlatRound.coeff A i)
    rw [al,az,Matrix.mul_smul,Matrix.mul_smul,trace_smul,trace_smul] at b
    exact mul_left_cancel₀ (by exact_mod_cast ep.ne' : (e:ℂ) ≠ 0) b
  have half : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
  dsimp only
  refine ⟨hh,by rw [trace_add,trace_smul,smul_eq_mul],?_,?_,?_⟩
  · rw [energy,hh.eq]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,kk,rr,
      trace_add,trace_smul,smul_eq_mul,trace_mul_comm K R,rk,trace_zero,half,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re]
    ring
  · have h : FlatSpill.spread A (K+(1/2:ℂ) • R) =
        FlatSpill.spread A K + (1/2:ℂ) • FlatSpill.spread A R := by
      simp only [FlatSpill.spread,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
        sum_add_distrib,smul_sum]
    rw [h,al,az,smul_add,smul_comm (1/2:ℂ) (e:ℂ)]
  · have z := congrArg (fun X => X.trace.re) sl
    simp only [Matrix.add_mul,trace_add,Complex.add_re] at z
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,cross,half,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    linarith only [z,prod_nonneg rp zl]

lemma tests {g : ℝ} (_gp : 1 ≤ g) (d : S.trace.re-K.trace.re ≤ 2*g)
    (kh : K.IsHermitian) (kk : K*K=K) (sh : S.IsHermitian) (ss : S*S=S)
    (sk : S*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (sl : S*L=L) (lt : L.trace=K.trace)
    (tp : T.PosSemidef) (tt : T.trace=(S-K).trace)
    (uh : U.IsHermitian) (small : energy (U*U) ≤ (1/10000:ℝ)^2)
    (kw : 96/100*g ≤ (U*K).trace.re) :
    95/100*g ≤ (U*(K+(1/2:ℂ) • (S-K))).trace.re ∧
    91/100*g ≤ (U*(L+(1/2:ℂ) • T)).trace.re := by
  obtain ⟨rp,_,sp⟩ := inside kh kk sh ss sk lp lc sl
  have a := (sides uh small rp).1
  have b := (sides uh small sp).2
  have f := (sides uh small tp).1
  have half : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
  simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,trace_add,trace_smul,trace_sub,
    tt,lt,smul_eq_mul,half,Complex.add_re,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at a b f ⊢
  constructor <;> linarith only [d,kw,a,b,f]

lemma polar_mid (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (mh : M.IsHermitian) (mt : M.trace=0) (mp : part A M=0)
    (ue : U=J A M 1) (uh : U.IsHermitian)
    (kh : K.IsHermitian) {N : ℝ} (kt : K.trace=(N:ℂ))
    (sq : (∑ i, FlatRound.coeff A i * FlatRound.coeff A i)=(e:ℂ) • (1:Mat m))
    (ls : FlatSpill.spread A K=(e:ℂ) • L) {p : ℝ} (pn : (r:ℝ)*p=N) :
    ∃ z : ℝ, 3*((U*K).trace.re + energy U/2)-9/4*energy M ≤ z ∧
      e*((K*L).trace.re + (U*L).trace.re - energy U/4) ≤
        c*(energy K+(U*K).trace.re+energy U/4) - c*(3-4*c-2*c^2*(r+2))*z +
          c*(-1+2*c+c^2*(r+1))*(r*p^2) := by
  let H := K+(1/2:ℂ) • U
  have hh : H.IsHermitian := by
    change Hᴴ=H
    simp [H,kh.eq,uh.eq]
  have tu : U.trace=0 := by
    rw [ue,J_trace,Matrix.mul_one,FlatAction.eigen h _ mt,mp,sub_zero,trace_smul,
      mt,smul_zero]
  have th : H.trace=((r:ℝ)*p:ℝ) := by
    rw [show H=K+(1/2:ℂ) • U from rfl,trace_add,trace_smul,tu,smul_zero,add_zero,
      kt,pn]
  have eu : (U*H).trace.re=(U*K).trace.re+energy U/2 := by
    rw [show H=K+(1/2:ℂ) • U from rfl,Matrix.mul_add,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      energy,uh.eq]
    ring
  have ke : energy H=energy K+(U*K).trace.re+energy U/4 := by
    rw [energy,hh.eq,show H=K+(1/2:ℂ) • U from rfl]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
      trace_smul,smul_eq_mul,trace_mul_comm K U,
      show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,energy,uh.eq,kh.eq]
    ring
  have lo := centered_bias mh mt ha hh p
  rw [← ue,eu] at lo
  refine ⟨_,lo,?_⟩
  have up := quadratic h ha ht hg hh th
  rw [ke] at up
  exact (lower_spread ha uh sq ls).trans up



lemma quota {x g n c e G u w y z b f a d : ℝ}
    (xp : 0 < x) (ng : 1 ≤ g) (eg : 99/100 ≤ e*x) (ck : c*x ≤ 1) (ce : e ≤ c)
    (lb : 98/100*g ≤ u) (gl : G ≤ g)
    (kw : 95/100*g ≤ w) (yp : 91/100*g ≤ y)
    (bl : 99/100 ≤ x*b) (fu : x*f ≤ g/1000)
    (en : x*(c-e)*(n+d/2) ≤ 1002/1000*g)
    (zb : 3*(w+u/2)-9/4*G ≤ z)
    (ap : n ≤ a) (dn : 0 ≤ d) (dg : d ≤ 2*g)
    (h : e*(a+y-u/4) ≤ c*(n+d/4+w+u/4)-b*z+f) : False := by
  have wp : 0 ≤ w := by linarith
  have eu : e*x ≤ 1 := (mul_le_mul_of_nonneg_right ce xp.le).trans ck
  have up : 0 ≤ u := by linarith
  have zp : 0 ≤ z := by linarith
  have ep : 0 ≤ e*x := by linarith
  have dd := mul_le_mul_of_nonneg_right (sub_nonneg.mpr ce) (mul_nonneg xp.le dn)
  linarith only [ng,kw,gl,lb,zb,yp,en,fu,dg,dd,
    mul_le_mul_of_nonneg_right ck dn,mul_le_mul_of_nonneg_left ap ep,
    mul_le_mul_of_nonneg_left h xp.le,
    mul_le_mul_of_nonneg_right ck wp,mul_le_mul_of_nonneg_right ck up,
    mul_le_mul_of_nonneg_right eu up,mul_le_mul_of_nonneg_right bl zp,
    mul_le_mul_of_nonneg_right eg (show 0 ≤ y by linarith)]


lemma blend {g : ℝ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0<c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (eg : g=(r+1)*((k:ℝ)-1-t)) (gp : 1 ≤ g) (ng : n+g+2=(k:ℝ))
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=(n:ℂ))
    (mh : M.IsHermitian) (mt : M.trace=0) (mp : part A M=0)
    (ue : U=J A M 1) (uh : U.IsHermitian)
    (kw : 96/100*g ≤ (U*K).trace.re)
    (small : energy (U*U) ≤ (1/10000:ℝ)^2) (gl : energy M ≤ g)
    (lb : 98/100*g ≤ energy U)
    (sh : S.IsHermitian) (ss : S*S=S) (sk : S*K=K)
    (sa : S*FlatSpill.spread A K=FlatSpill.spread A K)
    (sz : S.rank<k) : False := by
  let e := c*((r:ℝ)*c+3)-1
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  obtain ⟨_,sl,ck,ce,_,ee⟩ := parameters (e:=e) hk hr et up dk rfl
  have ep : 0 < e := pos_of_mul_pos_left (show 0 < e*k by linarith) kp.le
  obtain ⟨_,sq⟩ := interval_data h ha ht hg hc rfl ce
  obtain ⟨L,lp,lc,lt,ls⟩ := transported ha ep sq kh kk
  have sl' : S*L=L := by
    rw [ls,Matrix.mul_smul] at sa
    exact by
      have nz : (e:ℂ) ≠ 0 := by exact_mod_cast ep.ne'
      simpa only [inv_smul_smul₀ nz] using congrArg (fun X => (e:ℂ)⁻¹ • X) sa
  let R := S-K
  obtain ⟨pr,rr,_⟩ := inside kh kk sh ss sk lp lc sl'
  have rk : R*K=0 := by rw [show R=S-K from rfl,Matrix.sub_mul,sk,kk,sub_self]
  obtain ⟨T,tp,_,tt,ts⟩ := transported ha ep sq pr.1 rr
  have st := FlatRank.proj_rank S ss
  let d := (S.rank:ℝ)-n
  have rt : R.trace=(d:ℂ) := by
    rw [show R=S-K from rfl,trace_sub,st,kt]
    simp [d]
  have rt' : R.trace.re=d := by rw [rt,Complex.ofReal_re]
  have dn : 0 ≤ d := by rw [← rt']; exact pr.trace_nonneg.1
  have sr : (S.rank:ℝ)+1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt sz : S.rank+1 ≤ k)
  have dg : d ≤ 2*g := by unfold d; linarith only [ng,sr,gp]
  have sd : S.trace.re-K.trace.re ≤ 2*g := by
    rw [st,kt,Complex.natCast_re,Complex.natCast_re]; exact dg
  have add : (K+R)*L=L := by rw [show K+R=S by unfold R; abel,sl']
  obtain ⟨hh,trh,en,ah,ad⟩ := midpoint A kh kk pr rr rk lp add tp ep ls ts
  obtain ⟨w,y⟩ := tests gp sd kh kk sh ss sk lp lc sl' lt tp tt uh small kw
  let N := (n:ℝ)+d/2
  let p := N/r
  have pn : (r:ℝ)*p=N := by unfold p; field_simp
  have np : 0 ≤ N := by unfold N; positivity
  have nx : N ≤ k := by unfold N; linarith only [dg,ng]
  have th : (K+(1/2:ℂ) • R).trace=(N:ℂ) := by
    rw [trh,kt,rt]
    simp [N]
    ring
  obtain ⟨bl,fu,cn,_,_⟩ := factors hk hr up et rfl ce ck sl hc gp eg np nx pn
  obtain ⟨z,vb,vu⟩ := polar_mid h ha ht hg mh mt mp ue uh hh th sq ah pn
  rw [lt,kt,Complex.natCast_re] at ad
  rw [kt,Complex.natCast_re,rt'] at en
  rw [en] at vu
  exact FlatSpan.quota kp gp ee ck ce lb gl w y bl fu cn vb ad dn dg vu

lemma large {g : ℝ}
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (dims : (m:ℝ)+k*k=k*(r:ℝ)+1+n) (nx : (n:ℝ) ≤ k)
    (eg : g=(r+1)*((k:ℝ)-1-t)) (gp : 1 ≤ g)
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=n) (jk : J A P 1 * K=0)
    (kw : 96/100*g ≤ (J A (1+B-(k:ℂ) • P) 1 * K).trace.re)
    (ng : n+g+2=(k:ℝ)) (hk0 : 1000000000 ≤ (k:ℝ))
    (gb : g < Real.sqrt k + 6) :
    (∀ Z : Mat m, J A P 1 * Z=0 → K*Z=Z) ∧
    ∀ S : Mat m, S.IsHermitian → S*S=S → S*K=K →
      S*FlatSpill.spread A K=FlatSpill.spread A K → k ≤ S.rank := by
  let M := 1+B-(k:ℂ) • P
  let U := J A M 1
  let e := c*((r:ℝ)*c+3)-1
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  obtain ⟨t1,sl,ck,ce,_,ee⟩ := parameters (e:=e) hk hr et up dk rfl
  have mt : M.trace=0 := by
    rw [show M=1+B-(k:ℂ) • P from rfl,trace_sub,trace_add,z.bt,trace_smul,z.pk,
      trace_one,Fintype.card_fin,show (r:ℂ)=(k:ℂ)^2 from by exact_mod_cast hr,smul_eq_mul]
    ring
  have ip : part A 1=0 := by simp [part,ht]
  have mp : part A M=0 := by
    unfold M
    rw [part_sub,part_add,z.bp,part_scale,← z.link,ip,zero_add,sub_self]
  have mh : M.IsHermitian := by
    change Mᴴ=M
    simp [M,z.ph.eq,z.bh.eq]
  have uh : U.IsHermitian := J_herm ha mh Matrix.isHermitian_one
  obtain ⟨W,wh,_,wp,we⟩ := gap h ha ht hg hc hr hk z ac et up t1 kh kk kt jk dims
  have gx : g+2 ≤ (k:ℝ) := by linarith only [ng,show 0 ≤ (n:ℝ) by positivity]
  refine ⟨ker_full kh kk jk wh wp (we.trans_lt (gap_small hk hr et eg gx up dk)),?_⟩
  let p := (n:ℝ)/r
  have pn : (r:ℝ)*p=n := by unfold p; field_simp
  obtain ⟨_,_,_,al,au⟩ := factors hk hr up et rfl ce ck sl hc gp eg (Nat.cast_nonneg n) nx pn
  have em : energy M=(r:ℝ)*((k:ℝ)-1-t) := FlatDeficit.residual_energy z hr
  have el : energy M ≤ g := by linarith
  have eg0 : 99/100*g ≤ energy M := by
    have hr1 : 99 ≤ (r:ℝ) := by rw [hr]; nlinarith
    linarith only [em,eg,mul_le_mul_of_nonneg_right hr1 (show 0 ≤ (k:ℝ)-1-t by linarith)]
  have eu : energy U=c*(t+1)*energy M := by
    rw [show U=J A M 1 from rfl,J_left_energy ha hg,genR h ha ht hg,mp,mt,← et]
    simp [energy]
  have ul : 98/100*g ≤ energy U := by
    linarith only [gp,eg0,eu,mul_le_mul_of_nonneg_right al (FlatAction.ep M)]
  have uc : energy U ≤ energy M := by
    linarith only [eu,mul_le_mul_of_nonneg_right au (FlatAction.ep M)]
  have c2 : c ≤ 1/2 := by linarith only [ck,mul_le_mul_of_nonneg_right hk hc.le,hc]
  have cr : c^2*r ≤ 1 := by
    rw [hr,← mul_pow]; nlinarith only [ck,show 0≤c*(k:ℝ) by positivity]
  rw [et] at au
  have lf := FlatRank.fourth h ha ht hg hc rp c2 cr au M mh mp U uh rfl uc
  have small := tiny hk0 hr gp gb (show energy (U*U)*r ≤ 8*g^2 from
    lf.trans (by nlinarith only [mul_self_le_mul_self (FlatAction.ep M) el]))
  intro S sh ss sk sa
  by_contra! sz
  exact blend h ha ht hg hc hr hk et up dk eg gp ng kh kk kt mh mt mp
    rfl uh kw small el ul sh ss sk sa sz

end
end FlatSpan

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_single_code_product_span {r m k : ℕ} (hr : r=k^2) (hk : 1000000000 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    m+r+1 < k*(r+1) →
    ∃ (n : ℕ) (K : Matrix (Fin m) (Fin m) ℂ),
      m+k*k=k*r+1+n ∧ K.IsHermitian ∧ K*K=K ∧ K.trace=n ∧
      FlatFloor.J A P 1 * K=0 ∧
      (∀ Z : Matrix (Fin m) (Fin m) ℂ, FlatFloor.J A P 1 * Z=0 → K*Z=Z) ∧
      ∀ S : Matrix (Fin m) (Fin m) ℂ, S.IsHermitian → S*S=S → S*K=K →
        S*FlatSpill.spread A K=FlatSpill.spread A K → k ≤ S.rank := by
  have kl : 1024 ≤ k := by omega
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hr' : 2 ≤ r := by rw [hr]; nlinarith
  have kp : 0 < k := by omega
  have lower := flat_observable_compression_columns hr' kp A c hc ha ht hg hf P ph pp pk hp
  have upper := (flat_observable_scalar_compression_bound hr' kp A c hc ha ht hg hf P ph pp pk hp).2
  have up : m+r+1 ≤ k*(r+1) := by
    apply Nat.le_of_mul_le_mul_left _ kp
    rwa [← Nat.mul_assoc,← sq,← hr]
  let g := k*(r+1)-(m+r+1)
  have gs : m+r+1+g=k*(r+1) := Nat.add_sub_of_le up
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le lower
  have kr : k ≤ r := by rw [hr]; nlinarith
  have sn : m+k*k=k*r+1+n := by
    rw [Nat.mul_sub] at hn
    have l := Nat.mul_le_mul_left k kr
    omega
  have ng : n+g+2=k := by
    rw [pow_two] at hr
    rw [Nat.mul_add,Nat.mul_one] at gs
    omega
  let t := c*(r:ℝ)
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg]; unfold t; ring
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have eg : (g:ℝ) = (r+1)*((k:ℝ)-1-t) := by
    have gr : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [st,gr]
  have hk' : 1024 ≤ (k:ℝ) := by exact_mod_cast kl
  have kp' : 0 < (k:ℝ) := by exact_mod_cast kp
  have q : t+1 ≤ (k:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ)+1 by positivity)
    linarith only [eg, show 0 ≤ (g:ℝ) by positivity]
  have dk : ((k:ℝ)-1-t)*k ≤ 1 := by
    apply le_of_mul_le_mul_right _ kp'
    rw [er] at eg
    have gg : (g:ℝ) ≤ k := by exact_mod_cast (by omega : g ≤ k)
    linarith only [eg,q,gg]
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  choose a ac using hp
  intro hm
  obtain ⟨K,kh,kk,kt,jk,kw⟩ := FlatSpill.kernel h ha ht hg hc z ac hr kl rfl sn hm
  have dim : (m:ℝ)+k*k=k*(r:ℝ)+1+n := by exact_mod_cast sn
  have nx : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  have gp : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have gr : (g:ℝ)=k*((r:ℝ)+1)-(m+r+1) := by
    have gh : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [gh]
  rw [← gr] at kw
  have gb := flat_observable_single_code_additive_gap hr (by omega) A c hc ha ht hg hf P ph pp pk
    (fun i => ⟨a i, ac i⟩)
  rw [← gr] at gb
  refine ⟨n,K,sn,kh,kk,kt,jk,?_⟩
  exact FlatSpan.large h ha ht hg hc er hk' z ac rfl q dk dim nx eg gp kh kk kt jk kw
    (by exact_mod_cast ng) (by exact_mod_cast hk) gb
