import AFTD.Prelude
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
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# flat_observable_single_code_product_obstruction

Topic: quantum   Node: b4d2b09f2378

Provenance: original. Related work: OP-4066. The operator T occurs in flat_observable_spectral_rounding. The compression uses flat_observable_kernel_variance and flat_observable_single_code_spectral_floor. Related background in arXiv:2610.36076 Theorem 2 and arXiv:1102.0948 Corollary 5.

Let k, r, m be natural numbers, k ≥ 1024 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Write Π(X) for the sum over i of tr(A_i X) A_i. Let T be the block matrix with block (i,j) equal to Π(A_i A_j), acting on the tensor product of the observable coefficient space and the r-dimensional state space. If m+r+1<k(r+1), then T+I/r is not positive semidefinite.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor
set_option maxHeartbeats 1800000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {Y : Fam r n} {c t : ℝ} {P B : Mat r}

private lemma kernel_coeff (ha : ∀ i, (A i).IsHermitian)
    (yp : ∀ j, part A (Y j) = Y j)
    (yg : ∀ i j, ((Y i)ᴴ * Y j).trace = if i=j then 1 else 0)
    (yd : ∀ j, P*Y j=0) (B : Mat r) (k : ℕ) :
    ∃ K : Mat m, K.IsHermitian ∧ K*K=K ∧ K.trace=n ∧ J A P 1 * K=0 ∧
      (J A (1+B-(k:ℂ) • P) 1 * K).trace.re =
        (n:ℝ) + ∑ j, ((Y j)ᴴ*(B*Y j)).trace.re := by
  let C : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => (A i * Y j).trace
  have left (j : Fin n) (X : Mat r) :
      ∑ i, Cᴴ j i * (A i * X).trace = ((Y j)ᴴ * X).trace := by
    have h := congrArg (fun Z : Mat r => (Zᴴ * X).trace) (yp j)
    simpa only [C,part,conjTranspose_apply,of_apply,conjTranspose_sum,conjTranspose_smul,
      Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,fun i => (ha i).eq] using h
  have right (X : Mat r) (i : Fin m) (j : Fin n) :
      (J A X 1 * C) i j = (A i * (X * Y j)).trace := by
    have h := congrArg (fun Z : Mat r => (A i * X * Z).trace) (yp j)
    rw [Matrix.mul_apply,← Matrix.mul_assoc]
    simp only [C,FlatFloor.J,of_apply,Matrix.mul_one]
    simp only [part,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul] at h
    refine Eq.trans ?_ h
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have orth : Cᴴ * C = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact (left i (Y j)).trans (yg i j)
  have ann : J A P 1 * C = 0 := by
    ext i j
    rw [right,yd,Matrix.mul_zero,trace_zero,Matrix.zero_apply]
  refine ⟨C*Cᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · show (C*Cᴴ)ᴴ=C*Cᴴ
    rw [conjTranspose_mul,conjTranspose_conjTranspose]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ,orth,Matrix.one_mul]
  · rw [trace_mul_comm,orth,trace_one,Fintype.card_fin]
  · rw [← Matrix.mul_assoc,ann,Matrix.zero_mul]
  · let M : Mat r := 1+B-(k:ℂ) • P
    have diagval (j : Fin n) : (Cᴴ * (J A M 1 * C)) j j = 1 + ((Y j)ᴴ*(B*Y j)).trace := by
      rw [Matrix.mul_apply]
      simp_rw [right]
      rw [left]
      simp only [M,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,yd,
        smul_zero,sub_zero,Matrix.mul_add,trace_add,yg,if_true]
    rw [← Matrix.mul_assoc,trace_mul_comm]
    change (∑ j, (Cᴴ * (J A M 1 * C)) j j).re = _
    simp [diagval,Complex.re_sum,sum_add_distrib]

lemma kernel (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) (hc : 0<c)
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (hr : r=k^2) (hk : 1024≤k) (et : t=c*r)
    (hn : m+k*k=k*r+1+n) (hm : m+r+1<k*(r+1)) :
    ∃ K : Mat m, K.IsHermitian ∧ K*K=K ∧ K.trace=n ∧ J A P 1 * K=0 ∧
      (96:ℝ)/100*((k:ℝ)*(r+1)-(m+r+1)) ≤ (J A (1+B-(k:ℂ) • P) 1 * K).trace.re := by
  obtain ⟨Y,yp,yg,yd⟩ := FlatKer.exists_family ha hg z.pp z.pk ac hn
  obtain ⟨K,kh,kk,kt,ka,kw⟩ := kernel_coeff ha yp yg yd B k
  refine ⟨K,kh,kk,kt,ka,?_⟩
  rw [kw]
  have kp : 0 < k := by omega
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  have tp : 0 < t := by rw [et]; positivity
  have jk : 1024 ≤ (k:ℝ) := by exact_mod_cast hk
  have er : (r:ℝ)=(k:ℝ)^2 := by exact_mod_cast hr
  have st : (m:ℝ) = t*(r+1) := by rw [QUniform.scale h ht hg,et]; ring
  have hn' : t*((k:ℝ)^2+1)=k*((k:ℝ)^2-k)+1+n := by
    have eq : (m:ℝ)+k*k=k*(r:ℝ)+1+n := by exact_mod_cast hn
    rw [← er,← st]
    linarith only [eq]
  have lt : t+1 < (k:ℝ) := by
    have a : (m:ℝ)+r+1<k*((r:ℝ)+1) := by exact_mod_cast hm
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r:ℝ)+1 by positivity)
    linarith only [a,st]
  have u := FlatTilt.tilt h ha ht hg et tp rp z er yp yg yd (Real.sqrt k)
  have l := (FlatCode.residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos).2
  rw [er] at l u
  let d := (k:ℝ)-1-t
  have dp : 0 < d := by unfold d; linarith
  have en : (n:ℝ)+((k:ℝ)^2+1)*d+2=k := by unfold d; linarith only [hn']
  have ks : 0 < Real.sqrt (k:ℝ) := by positivity
  have es := Real.sq_sqrt (show 0 ≤ (k:ℝ) by positivity)
  have np : 0 ≤ (n:ℝ) := by positivity
  have low := FlatTilt.number (show 10 ≤ (k:ℝ) by linarith) np dp rfl en ks es l u
  let g := (k:ℝ)*(r+1)-(m+r+1)
  have eg : g=((k:ℝ)^2+1)*d := by unfold g d; rw [st,er]; ring
  have gp : 0 ≤ g := by rw [eg]; positivity
  have bound : (96:ℝ)/100*k ≤ (k:ℝ)-Real.sqrt k-3 := by
    linarith only [jk,es,sq_nonneg (Real.sqrt (k:ℝ)-32)]
  rw [← eg] at low
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by positivity)
  change (k:ℝ)*(96/100*g) ≤ _
  linarith only [mul_le_mul_of_nonneg_right bound gp,low]

end
end FlatSpill

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t : ℝ} {P B : Mat r} {K : Mat m}

private lemma gap_line {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P) :
    J A P P * J A P P = (J A P P).trace • J A P P := by
  have ej (i j : Fin m) : J A P P i j = a j * (A i * P).trace := by
    simp only [FlatFloor.J,Matrix.of_apply,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P,ac,Matrix.mul_smul,trace_smul,smul_eq_mul]
  ext i j
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  change _ = (∑ l, J A P P l l) * J A P P i j
  rw [sum_mul]
  exact sum_congr rfl fun l _ => by simp only [ej]; ring

private lemma gap_energy {W N : Mat m} (kh : K.IsHermitian) (kk : K*K=K)
    (wh : W.IsHermitian) (wk : W*K=0) (ww : W-W*W=N) :
    energy (1-K-W) = (m:ℝ) - K.trace.re - W.trace.re - N.trace.re := by
  have kw : K*W=0 := by
    simpa only [conjTranspose_mul,kh.eq,wh.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose wk
  have sq : (1-K-W)ᴴ * (1-K-W) = 1-K-W-N := by
    rw [← ww]
    simp only [conjTranspose_sub,conjTranspose_one,kh.eq,wh.eq,Matrix.sub_mul,
      Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,kk,kw,wk]
    abel
  simp only [energy,sq,trace_sub,trace_one,Fintype.card_fin,Complex.sub_re,Complex.natCast_re]

lemma gap (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (t1 : 1 ≤ t)
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=(n:ℂ))
    (jk : J A P 1 * K=0)
    (dims : (m:ℝ)+k*k=k*(r:ℝ)+1+n) :
    ∃ W : Mat m, W.IsHermitian ∧ W*K=0 ∧ ((k:ℂ) • J A P 1 - W).PosSemidef ∧
      energy (1-K-W) ≤ (1-c*k)*(r*((k:ℝ)-1-t)) := by
  let Q := 1-P
  let L := (r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B)
  let d := (k:ℝ)-1-t
  let M := 1+B-(k:ℂ) • P
  let S := M+(d:ℂ) • (1:Mat r)
  let N := J A P S
  let W₀ := (k:ℂ) • J A P Q
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  have qh : Q.IsHermitian := by
    change Qᴴ=Q
    simp only [Q,conjTranspose_sub,conjTranspose_one,z.ph.eq]
  have qz : Q*P=0 := by rw [show Q=1-P from rfl,Matrix.sub_mul,Matrix.one_mul,z.pp,sub_self]
  have qp : Q*Q=Q := by
    change Q*(1-P)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,qz,sub_zero]
  obtain ⟨sh,sp,ss,se,st,vis⟩ := supported (S:=S) (Q:=Q) (d:=d) z hr rfl rfl rfl
  obtain ⟨col,av,lp,lh⟩ := column_real (L:=L) h ha z ac hr rp et rfl
  have hk' : 64 ≤ (k:ℝ) := by linarith
  have ck := (real_limits hk' hc (t:=t) (by rw [et,hr]) up).2.1
  have equation : (k:ℂ)^2 • (Q*L*Q)=(k:ℂ) • Q - S := by
    rw [show (k:ℂ)^2=(r:ℂ) by exact_mod_cast hr.symm]
    have rc : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by exact_mod_cast rp.ne')
    rw [se,show L=(r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B) from rfl,Matrix.mul_smul,
      Matrix.smul_mul,smul_inv_smul₀ rc]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,qp]
    unfold d
    push_cast
    module
  have lz : L*P=0 := by
    unfold L
    rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,z.be,sub_self,smul_zero]
  obtain ⟨wp,_,ww,_,_⟩ := Wfacts (M:=M) (N:=N) (W:=W₀) ha hg z rfl qh qp qz ck lz col lh equation rfl rfl rfl
  have wt : W₀.trace=(r:ℂ)*t := sign_rough z hr rp rfl rfl av
  have nt : N.trace.re=c*k*(r*d) := by
    have p0 : part A 1 = 0 := by simp [part,ht]
    rw [p0,smul_zero] at vis
    have g : (part A P*S).trace=0 := by
      rw [FlatAction.self,vis,Matrix.mul_zero,trace_zero]
    unfold N
    rw [J_trace,eq_sub_of_add_eq (channel h P),z.pk,Matrix.sub_mul,Matrix.smul_mul,
      Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,g,trace_add,
      trace_mul_comm P,sp,trace_zero,trace_smul,st]
    simp only [smul_eq_mul,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,
      zero_mul,mul_zero,sub_zero,zero_add,add_zero]
    ring
  let G := J A P P
  let α := (k:ℂ)/(t:ℂ)
  let F := α • G
  have j : J A P 1 = J A P Q + G := by
    have u := J_lin A P 1 1 P
    rw [one_smul,one_smul] at u
    exact (sub_eq_iff_eq_add.mp u.symm)
  have gp : G.PosSemidef := by
    apply J_pos ha z.ph z.pp
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have realα : α = (((k:ℝ)/t:ℝ):ℂ) := by simp only [α,Complex.ofReal_div,Complex.ofReal_natCast]
  have ap : 0 ≤ α := by
    rw [realα]
    exact ⟨div_nonneg kp.le (by linarith),rfl⟩
  have ak : 0 ≤ (k:ℂ)-α := by
    have eq : (k:ℂ)-α = (((k:ℝ)-k/t:ℝ):ℂ) := by rw [realα,Complex.ofReal_sub,Complex.ofReal_natCast]
    rw [eq]
    exact ⟨sub_nonneg.mpr (div_le_self kp.le t1),rfl⟩
  have fp : F.PosSemidef := gp.smul ap
  have ft : F.trace=1 := by
    unfold F α G
    rw [trace_smul,J_trace,av,Matrix.add_mul,Matrix.smul_mul,lz,smul_zero,zero_add,
      Matrix.smul_mul,z.pp,trace_smul,z.pk,smul_eq_mul,smul_eq_mul]
    have tn : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by linarith)
    rw [div_mul_eq_mul_div,div_eq_iff tn,one_mul,et,Complex.ofReal_mul,
      Complex.ofReal_natCast,show (r:ℂ)=(k:ℂ)^2 by exact_mod_cast hr]
    ring
  have fg : F*G=G := by
    change α • G * G = G
    have gg : G*G=G.trace • G := gap_line ac
    have u : α*G.trace=1 := by simpa only [F,trace_smul,smul_eq_mul] using ft
    rw [Matrix.smul_mul,gg,smul_smul,u,one_smul]
  have fq : F * J A P Q=0 := by
    unfold F G
    rw [Matrix.smul_mul,J_prod z.pp qz col,Matrix.mul_assoc Q L,lz,Matrix.mul_zero]
    ext i j; simp [FlatFloor.J]
  have fj : F * J A P 1=G := by rw [j,Matrix.mul_add,fq,zero_add,fg]
  have gk : G*K=0 := by rw [← fj,Matrix.mul_assoc,jk,Matrix.mul_zero]
  have fk : F*K=0 := by rw [show F=α • G from rfl,Matrix.smul_mul,gk,smul_zero]
  have fw : F * W₀=0 := by rw [show W₀=(k:ℂ) • J A P Q from rfl,Matrix.mul_smul,fq,smul_zero]
  have wf : W₀ * F=0 := by
    simpa only [conjTranspose_mul,fp.1.eq,wp.1.eq,conjTranspose_zero] using
      congrArg Matrix.conjTranspose fw
  have ff : F * F=F := by
    calc
      F * F = F * (α • G) := rfl
      _ = α • G := by rw [Matrix.mul_smul,fg]
      _ = F := rfl
  have wk : W₀ * K=0 := by
    rw [j,Matrix.add_mul] at jk
    rw [gk,add_zero] at jk
    rw [show W₀=(k:ℂ) • J A P Q from rfl,Matrix.smul_mul,jk,smul_zero]
  refine ⟨W₀+F,(wp.add fp).1,by rw [Matrix.add_mul,wk,fk,add_zero],?_,?_⟩
  · rw [j,smul_add,show W₀=(k:ℂ) • J A P Q from rfl,add_sub_add_left_eq_sub]
    change ((k:ℂ) • G - α • G).PosSemidef
    rw [← sub_smul]
    exact gp.smul ak
  · have eq : W₀+F-(W₀+F)*(W₀+F)=N := by
      rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,wf,fw,ff,add_zero,zero_add,
        add_sub_add_right_eq_sub,ww]
    rw [gap_energy kh kk (wp.add fp).1 (by rw [Matrix.add_mul,wk,fk,add_zero]) eq,
      kt,trace_add,wt,ft,nt]
    simp only [Complex.add_re,Complex.one_re,Complex.natCast_re,Complex.mul_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.ofReal_re]
    unfold d
    linarith only [dims,hr]

end
end FlatSpill

open scoped Matrix ComplexConjugate ComplexOrder Kronecker
open Matrix Finset QUniform
namespace FlatSpill
noncomputable section
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {K : Mat m} {X : Mat r} {c p : ℝ}

def spread (A : Fam r m) (K : Mat m) : Mat m :=
  ∑ i, FlatRound.coeff A i * K * FlatRound.coeff A i

lemma coeff_cycle (A : Fam r m) (i a v : Fin m) :
    FlatRound.coeff A i a v = FlatRound.coeff A v i a := by
  simp only [FlatRound.coeff, of_apply]
  rw [trace_mul_cycle']

lemma spread_entry (A : Fam r m) (K : Mat m) (i j : Fin m) :
    (Kᵀ * (FlatRound.coeff A i * FlatRound.coeff A j)).trace = spread A K i j := by
  simp only [spread, trace, diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
  rw [coeff_cycle A i a v, ← coeff_cycle A v b j]
  ring

lemma test_T (A : Fam r m) (K : Mat m) (X : Mat r) :
    (Kᵀ ⊗ₖ X * FlatRound.T A).trace = (FlatFloor.J A (part A X) 1 * K).trace := by
  have block : Kᵀ ⊗ₖ X = FlatIntegral.block (fun i j => K j i • X) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rfl
  rw [block, FlatRound.T, FlatRound.trprod]
  change _ = ∑ i, ∑ j, (FlatFloor.J A (part A X) 1) i j * K j i
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, ← FlatAction.self, FlatFloor.J, of_apply,
    Matrix.mul_one, ← Matrix.mul_assoc, trace_mul_cycle, mul_comm]

lemma test_TT (A : Fam r m) (K : Mat m) (X : Mat r) :
    (Kᵀ ⊗ₖ X * (FlatRound.T A * FlatRound.T A)).trace =
      (FlatFloor.J A X 1 * spread A K).trace := by
  have f : ∑ i, FlatRound.coeff A i ⊗ₖ A i = FlatRound.T A := by
    ext ⟨i,p⟩ ⟨j,q⟩
    simp only [FlatRound.coeff,FlatRound.T,FlatIntegral.block,part,of_apply,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply]
  rw [← f, trace_mul_comm (FlatFloor.J A X 1)]
  simp only [Matrix.sum_mul, Matrix.mul_sum, ← mul_kronecker_mul, trace_sum, trace_kronecker,
    spread_entry]
  change _ = ∑ i, ∑ j, spread A K i j * (FlatFloor.J A X 1) j i
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [FlatFloor.J, of_apply, Matrix.mul_one, ← Matrix.mul_assoc, trace_mul_cycle]

lemma test_nonneg (kp : K.PosSemidef) (xp : X.PosSemidef)
    {Z : FlatIntegral.Big r m} (zp : Z.PosSemidef) :
    0 ≤ (Kᵀ ⊗ₖ X * Z).trace.re := by
  obtain ⟨Y,hy⟩ := FlatCov.factor kp.transpose
  obtain ⟨V,hv⟩ := FlatCov.factor xp
  rw [← hy, ← hv, mul_kronecker_mul, ← conjTranspose_kronecker, trace_mul_cycle, trace_mul_cycle]
  simpa only [Complex.zero_re, Matrix.mul_assoc] using
    (zp.conjTranspose_mul_mul_same (Y ⊗ₖ V)).trace_nonneg.1

lemma contract (kp : K.PosSemidef) (xp : X.PosSemidef)
    (hp : ((((c-p:ℝ):ℂ) • FlatRound.T A + ((p*c:ℝ):ℂ) • 1) -
      FlatRound.T A * FlatRound.T A).PosSemidef) :
    (FlatFloor.J A X 1 * spread A K).trace.re ≤
      (c-p)*(FlatFloor.J A (part A X) 1 * K).trace.re + p*c*K.trace.re*X.trace.re := by
  have h := test_nonneg kp xp hp
  rw [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    trace_sub, trace_add, trace_smul, trace_smul, test_T, test_TT, trace_kronecker,
    trace_transpose, smul_eq_mul, smul_eq_mul] at h
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, (Complex.nonneg_iff.mp kp.trace_nonneg).2.symm] at h
  linarith only [h]
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

lemma projps (kh : K.IsHermitian) (kk : K*K=K) : K.PosSemidef := by
  simpa only [kh.eq,kk] using Matrix.posSemidef_conjTranspose_mul_self K

lemma pair (X Y : Mat m) (a : ℝ) (ap : 0 < a) :
    (X*Y).trace.re ≤ a*energy X + energy Y/(4*a) := by
  have cs : Complex.normSq (X*Y).trace ≤ energy X * energy Y := by
    simpa [FlatAction.es] using
      (FlatAction.cs (fun _ : Fin 1 => Xᴴ) (fun _ : Fin 1 => Y))
  have h := (Complex.re_sq_le_normSq _).trans cs
  apply le_of_sq_le_sq _ (by have := ep X; have := ep Y; positivity)
  rw [sq (X*Y).trace.re]
  refine h.trans ?_
  field_simp
  nlinarith only [sq_nonneg (4*a^2*energy X-energy Y)]

lemma defect (lp : L.PosSemidef) (lc : (1-L).PosSemidef) :
    energy L ≤ L.trace.re := by
  have h := prod_nonneg lp lc
  rw [Matrix.mul_sub,Matrix.mul_one,trace_sub,Complex.sub_re] at h
  rw [energy,lp.1.eq]
  linarith

lemma drift (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (lt : L.trace=K.trace) :
    energy (K-L) ≤ 2*(L.trace.re-(K*L).trace.re) := by
  have h := defect lp lc
  rw [energy,lp.1.eq] at h
  rw [energy,conjTranspose_sub,kh.eq,lp.1.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    kk,trace_sub,trace_sub,trace_sub,trace_mul_comm L K,← lt]
  simp only [Complex.sub_re]
  linarith

lemma corner_lost (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) :
    energy ((1-K)*L) ≤ L.trace.re-(K*L).trace.re := by
  have ts : ((1:Mat m)-K)* (1-K)=1-K := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,kk,sub_self,sub_zero]
  have cp : (1-K).PosSemidef := projps (Matrix.isHermitian_one.sub kh) ts
  have y := prod_nonneg cp (show (L-L*L).PosSemidef from by
    have q := lc.conjTranspose_mul_mul_same L
    have w := lp.conjTranspose_mul_mul_same (1-L)
    convert q.add w using 1
    rw [conjTranspose_sub,conjTranspose_one,lp.1.eq]
    noncomm_ring)
  rw [Matrix.mul_sub,trace_sub,Matrix.sub_mul (1:Mat m) K L,Matrix.one_mul,
    trace_sub,Complex.sub_re,Complex.sub_re] at y
  rw [energy,conjTranspose_mul,conjTranspose_sub,kh.eq,conjTranspose_one,lp.1.eq,
    Matrix.mul_assoc L,← Matrix.mul_assoc (1-K),ts,trace_mul_comm L,Matrix.mul_assoc]
  linarith only [y]


lemma leak {Jp : Mat m} {g : ℝ} (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (wk : W*K=0)
    (wp : (Jp-W).PosSemidef) (small : energy (1-K-W) ≤ g/512) :
    L.trace.re-(K*L).trace.re ≤ (Jp*L).trace.re+(L.trace.re-(K*L).trace.re)/20+5*g/512 := by
  have h := pair (1-K-W) ((1-K)*L) 5 (by norm_num)
  have sw : (1-K-W)*(1-K)=1-K-W := by
    rw [Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,
      kk,wk,sub_self,sub_zero,sub_zero]
  rw [← Matrix.mul_assoc,sw,Matrix.sub_mul,Matrix.sub_mul,Matrix.one_mul,trace_sub,trace_sub,
    Complex.sub_re,Complex.sub_re] at h
  have y := prod_nonneg wp lp
  rw [Matrix.sub_mul,trace_sub,Complex.sub_re] at y
  have b := corner_lost kh kk lp lc
  rw [Matrix.sub_mul,Matrix.one_mul] at b
  linarith only [h,y,small,b]


lemma small_part (kh : K.IsHermitian) (kk : K*K=K) (uh : U.IsHermitian) :
    energy (K*U+(1-K)*U*K) ≤ 2*energy (U*K) := by
  have v : K*(1-K)=0 := by rw [Matrix.mul_sub,Matrix.mul_one,kk,sub_self]
  have w : (1-K)*K=0 := by rw [Matrix.sub_mul,Matrix.one_mul,kk,sub_self]
  have a : (K*U)ᴴ*((1-K)*U*K)=0 := by
    rw [conjTranspose_mul,kh.eq,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ,
      v,Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul]
  have e : energy (K*U)=energy (U*K) := by
    rw [← es (K*U),conjTranspose_mul,kh.eq,uh.eq]
  have b : ((1-K)*U*K)ᴴ*(K*U)=0 := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_zero] using
      congrArg Matrix.conjTranspose a
  rw [diag_cross,a,b,trace_zero,Complex.zero_re,add_zero,add_zero,e]
  have g := ((projps kh kk).conjTranspose_mul_mul_same (U*K)).trace_nonneg.1
  have q : (1-K)*(1-K)=1-K := by rw [Matrix.mul_sub,Matrix.mul_one,w,sub_zero]
  unfold energy
  rw [Matrix.mul_assoc (1-K),conjTranspose_mul (1-K) (U*K),
    conjTranspose_sub,conjTranspose_one,kh.eq,Matrix.mul_assoc,← Matrix.mul_assoc (1-K),
    q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,trace_sub,Complex.sub_re]
  rw [Matrix.mul_assoc,Complex.zero_re] at g
  linarith only [g]


lemma lower {g : ℝ} (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (lt : L.trace=K.trace)
    (uh : U.IsHermitian) (u0 : (U+(1/64 : ℂ) • (1 : Mat m)).PosSemidef)
    (small : energy (U*K) ≤ g/12) :
    (U*K).trace.re ≤ (U*L).trace.re+(1/5+1/64)*(L.trace.re-(K*L).trace.re)+5*g/12 := by
  let H := 1-K
  have h : Hᴴ=H := by rw [show H=1-K from rfl,conjTranspose_sub,kh.eq,conjTranspose_one]
  have v : H*K=0 := by unfold H; rw [Matrix.sub_mul,Matrix.one_mul,kk,sub_self]
  have q : H*H=H := by change H*(1-K)=H; rw [Matrix.mul_sub,Matrix.mul_one,v,sub_zero]
  have l := prod_nonneg (u0.conjTranspose_mul_mul_same H) lp
  rw [h,Matrix.mul_add H U,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,q,
    Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul,
    show (1/64:ℂ)=((1/64:ℝ):ℂ) by norm_num,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
  have hh : (H*L).trace.re=L.trace.re-(K*L).trace.re := by
    unfold H; rw [Matrix.sub_mul,Matrix.one_mul,trace_sub,Complex.sub_re]
  rw [hh] at l
  have d := pair (K*U+H*U*K) (K-L) (5/2) (by norm_num)
  have p : K*U+H*U*K=U-H*U*H := by unfold H; noncomm_ring
  have f := small_part kh kk uh
  change energy (K*U+H*U*K) ≤ _ at f
  rw [p] at f d
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc (H*U) H K,
    v,Matrix.mul_zero,trace_sub,trace_sub,trace_sub,trace_zero,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,Complex.zero_re] at d
  linarith only [drift kh kk lp lc lt,f,small,l,d]
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

open FlatIntegral FlatRound
lemma interval_data (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace = 0) (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hc : 0 < c) (ee : e=c*((r:ℝ)*c+3)-1) (ce : e ≤ c) :
    ((c:ℂ) • (1:Big r m) - T A).PosSemidef ∧
    (∑ i, coeff A i * coeff A i) = (e:ℂ) • (1 : Mat m) := by
  let d := c*((r:ℝ)+1)
  let b := c-1
  have hd : (d:ℂ) ≠ 0 := by unfold d; exact_mod_cast (show c*((r:ℝ)+1) ≠ 0 by positivity)
  obtain ⟨rr,xx,xr,rx⟩ := FlatRound.rel h ht hg
  have dc : (d:ℂ) = (c:ℂ)*(r+1) := by simp [d]
  have bc : (b:ℂ) = (c:ℂ)-1 := by simp [b]
  rw [← dc] at rr
  rw [← bc] at xr rx
  have eq : e=c*(1+d)-b^2 := by rw [ee]; unfold d b; ring
  refine ⟨?_, coeff_sq hg (rt A c b d e eq rr rx xx)⟩
  let F := (d:ℂ)⁻¹ • R A
  have dp : (d:ℂ) • F = R A := smul_inv_smul₀ hd _
  have ff : F*F=F := by
    unfold F
    rw [Matrix.smul_mul,Matrix.mul_smul,rr,inv_smul_smul₀ hd]
  have xf : X A*F=(b:ℂ) • F := by unfold F; rw [Matrix.mul_smul,xr,smul_comm]
  have fx : F*X A=(b:ℂ) • F := by unfold F; rw [Matrix.smul_mul,rx,smul_comm]
  have fh : Fᴴ=F := by simp [F,(FlatRound.herm ha).1.eq]
  have fp : F.PosSemidef := by
    simpa only [fh,ff] using Matrix.posSemidef_conjTranspose_mul_self F
  have sq := Matrix.posSemidef_conjTranspose_mul_self (X A-(b:ℂ) • F)
  rw [conjTranspose_sub,conjTranspose_smul,(FlatRound.herm ha).2.eq,fh,Complex.star_def,
    Complex.conj_ofReal] at sq
  have nn : 0 ≤ ((c-e:ℝ):ℂ) := by exact_mod_cast sub_nonneg.mpr ce
  convert sq.add (fp.smul nn) using 1
  have xx' : T A = (c:ℂ) • (1 + (d:ℂ) • F) - X A*X A := by rw [dp,← xx]; abel
  simp only [xx',Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    xf,fx,ff,eq]
  push_cast
  module
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

open FlatRound
lemma spread_order (ha : ∀ i, (A i).IsHermitian) (kp : K.PosSemidef) :
    (spread A K).PosSemidef := by
  have good (i : Fin m) : (coeff A i * K * coeff A i).PosSemidef := by
    simpa only [(coeff_herm ha i).eq] using kp.conjTranspose_mul_mul_same (coeff A i)
  unfold spread
  generalize (univ : Finset (Fin m)) = S
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Matrix.PosSemidef.zero
  | @insert i S hi ih => rw [sum_insert hi]; exact (good i).add ih

lemma transported (ha : ∀ i, (A i).IsHermitian)
    (ep : 0 < e) (eq : (∑ i, coeff A i * coeff A i) = (e:ℂ) • (1 : Mat m))
    (kh : K.IsHermitian) (kk : K*K=K) :
    ∃ L : Mat m, L.PosSemidef ∧ (1-L).PosSemidef ∧ L.trace=K.trace ∧
      spread A K=(e:ℂ) • L := by
  have en : (e:ℂ) ≠ 0 := by exact_mod_cast ep.ne'
  have pos : 0 ≤ (e:ℂ)⁻¹ := by rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr ep).le
  let L := (e:ℂ)⁻¹ • spread A K
  have l : spread A K=(e:ℂ) • L := (smul_inv_smul₀ en _).symm
  refine ⟨L,(spread_order ha (projps kh kk)).smul pos,?_,?_,l⟩
  · have cp : (1-K).PosSemidef := projps (Matrix.isHermitian_one.sub kh) (by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,kk,sub_self,sub_zero])
    have h := (spread_order ha cp).smul pos
    have a : spread A (1-K)=(e:ℂ) • (1 : Mat m)-spread A K := by
      simp only [spread,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,sum_sub_distrib,eq]
    rw [a,smul_sub,inv_smul_smul₀ en] at h
    exact h
  · have g : (spread A K).trace=((∑ i, coeff A i * coeff A i)*K).trace := by
      rw [spread,Matrix.sum_mul,trace_sum,trace_sum]
      exact sum_congr rfl fun i _ => by rw [trace_mul_cycle]
    rw [l,eq,Matrix.smul_mul,Matrix.one_mul,trace_smul (e:ℂ) K,trace_smul (e:ℂ) L] at g
    exact mul_left_cancel₀ en g
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

lemma parameters {x r c t e : ℝ} (hk : 1024 ≤ x) (hr : r=x^2)
    (et : t=c*r) (up : t+1 ≤ x) (dk : (x-1-t)*x ≤ 1)
    (ee : e=c*(r*c+3)-1) :
    1 ≤ t ∧ 1-c*x ≤ 1/512 ∧ c*x ≤ 1 ∧ e ≤ c ∧ (c-e)*x^2 ≤ 3 ∧ 99/100 ≤ e*x := by
  have kp : 0 < x := by linarith
  have du : x-1-t ≤ 1 := by nlinarith
  have q : c*x*x=t := by rw [et,hr]; ring
  have h1 : 1-c*x ≤ 1/512 := by nlinarith only [q,du,hk]
  have h2 : c*x ≤ 1 := by nlinarith only [q,kp,up]
  have v : (c-e)*x^2 = 1+2*(x-1-t)*x-(x-1-t)^2 := by
    rw [ee,et,hr]; ring
  have h3 : (c-e)*x^2 ≤ 3 := by linarith only [v,dk,sq_nonneg (x-1-t)]
  have h4 : e ≤ c := by
    have p : 0 ≤ (c-e)*x^2 := by
      rw [v]
      nlinarith only [pow_le_pow_left₀ (show 0 ≤ x-1-t by linarith) du 2,
        mul_nonneg (show 0 ≤ x-1-t by linarith) kp.le]
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left p (by positivity))
  refine ⟨by linarith, h1,h2,h4,h3,?_⟩
  apply le_of_mul_le_mul_right _ kp
  linarith only [mul_le_mul_of_nonneg_right h1 kp.le,h3,hk]

lemma scalar_tests {x n p c e w a b : ℝ} (x0 : 0 < x) (_n0 : 0 ≤ n) (nx : n ≤ x)
    (p0 : 0 < p) (px : p*x^2=1) (cx : c*x ≤ 1) (ce : e ≤ c) (ec : (c-e)*x^2 ≤ 3)
    (ee : 99/100 ≤ e*x) (wp : 0 ≤ w)
    (ca : e*a ≤ (c-p)*(w-n)+p*c*n*x^2)
    (cb : e*b+1/64*(e*n) ≤ p*c*n*(1/64*x^2)) :
    99/100*a ≤ w+1 ∧ 64*(99/100)*b ≤ 3 := by
  constructor
  · by_cases h : 0 ≤ a
    · have u : e*a ≤ c*w+p*n := by
        linarith only [ca,congrArg (fun z : ℝ => c*n*z) px,mul_nonneg p0.le wp]
      have v : p*n*x ≤ 1 := by
        linarith only [px,mul_le_mul_of_nonneg_right nx (show 0 ≤ p*x by positivity)]
      linarith only [mul_le_mul_of_nonneg_right u x0.le,mul_le_mul_of_nonneg_right ee h,
        mul_le_mul_of_nonneg_right cx wp,v]
    · linarith
  · by_cases h : 0 ≤ b
    · have u : 64*(e*b) ≤ (c-e)*n := by
        linarith only [cb,congrArg (fun z : ℝ => c*n*z) px]
      linarith only [mul_le_mul_of_nonneg_right u x0.le,mul_le_mul_of_nonneg_right ee h,
        mul_le_mul_of_nonneg_right nx (mul_nonneg (sub_nonneg.mpr ce) x0.le),ec]
    · linarith
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

lemma test_bounds {p : ℝ} (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (z : Mark A k t P B)
    (kp : K.PosSemidef) (kt : K.trace=n) (jk : J A P 1 * K=0)
    (lt : L.trace=K.trace) (ls : spread A K=(e:ℂ) • L)
    (em : M=1+B-(k:ℂ) • P) (mp : part A M=0) (mt : M.trace=0)
    (ip : part A 1=0) (mh : (M+(1/64:ℂ) • (1:Mat r)).PosSemidef)
    (poly : ((((c-p:ℝ):ℂ) • FlatRound.T A + ((p*c:ℝ):ℂ) • 1) -
      FlatRound.T A * FlatRound.T A).PosSemidef) :
    let w := (J A M 1 * K).trace.re
    let x := ((k:ℂ) • J A P 1 * L).trace.re
    let y := (J A M 1 * L).trace.re
    e*x ≤ (c-p)*(w-n)+p*c*n*(k:ℝ)^2 ∧
    e*y+1/64*(e*n) ≤ p*c*n*(1/64*r) := by
  have pp : P.PosSemidef := projps z.ph z.pp
  have b := contract kp pp poly
  have a := contract kp mh poly
  have ji : J A (M+(1/64:ℂ) • 1) 1 = J A M 1+(1/64:ℂ) • (1:Mat m) := by
    rw [← J_left_I hg]
    ext i j
    simp only [FlatFloor.J,of_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      trace_add,trace_smul,Matrix.add_apply,Matrix.smul_apply]
  have pi : part A (M+(1/64:ℂ) • 1)=0 := by
    rw [part_add,mp,part_scale,ip,smul_zero,add_zero]
  have jm : J A M 1=1+(k:ℂ) • J A (part A P) 1-(k:ℂ) • J A P 1 := by
    rw [em,z.link,← J_left_I hg]
    ext i j
    simp only [FlatFloor.J,of_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_sub,Matrix.sub_mul,trace_sub,trace_add,trace_smul,Matrix.add_apply,
      Matrix.sub_apply,Matrix.smul_apply]
  have jz : J A 0 1=0 := by ext; simp [FlatFloor.J]
  have q := mul_le_mul_of_nonneg_left b (show 0 ≤ (k:ℝ) by positivity)
  dsimp only
  constructor
  · rw [ls,Matrix.mul_smul,trace_smul,kt,z.pk] at q
    simp only [jm,Matrix.sub_mul,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,jk,
      smul_zero,sub_zero,trace_add,kt,trace_smul]
    simp only [smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.add_re] at q ⊢
    linarith only [q]
  · rw [pi,jz,Matrix.zero_mul,trace_zero,Complex.zero_re,ji,ls,Matrix.add_mul,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,trace_smul,lt,kt,
      trace_add,mt,zero_add,trace_smul,trace_one,Fintype.card_fin] at a
    simp only [smul_eq_mul,show (1/64:ℂ)=((1/64:ℝ):ℂ) by norm_num,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,
      Complex.natCast_im,zero_mul,sub_zero,Complex.add_re] at a
    linarith only [a]
end
end FlatSpill
open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSpill
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 3100
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {P B M : Mat r} {K L U W : Mat m}

lemma m_floor (z : Mark A k t P B) (hk : 1024 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (em : M=1+B-(k:ℂ) • P)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef) :
    (M + (1/64:ℂ) • (1:Mat r)).PosSemidef := by
  have kp : 0 < (k:ℝ) := by linarith
  have a : 0 ≤ 1/64-16/(k:ℝ) := by
    rw [sub_nonneg,div_le_iff₀ kp]
    linarith
  have b : 0 ≤ 1/64-((k:ℝ)-1-t) := by
    rw [sub_nonneg]
    apply le_of_mul_le_mul_right _ kp
    linarith only [hk,dk]
  have pp : P.PosSemidef := by
    simpa only [z.ph.eq,z.pp] using Matrix.posSemidef_conjTranspose_mul_self P
  have pq : ((1:Mat r)-P).PosSemidef := by
    have pp' := Matrix.posSemidef_conjTranspose_mul_self ((1:Mat r)-P)
    rw [conjTranspose_sub,conjTranspose_one,z.ph.eq,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,Matrix.mul_one,z.pp,sub_self,sub_zero] at pp'
    exact pp'
  have nn {x:ℝ} (hx:0≤x) : (0:ℂ)≤(x:ℂ) := ⟨hx,rfl⟩
  have pb : P*B=(t:ℂ) • P := by
    simpa [z.bh.eq,z.ph.eq] using congrArg Matrix.conjTranspose z.be
  have w := ((fl.conjTranspose_mul_mul_same (1-P)).add (pq.smul (nn a))).add
    (pp.smul (nn b))
  have f : (M+(1/64:ℂ) • (1:Mat r)).PosSemidef := by
    convert w using 1
    rw [em]
    simp only [conjTranspose_sub,conjTranspose_one,z.ph.eq,Matrix.sub_mul,Matrix.add_mul,
      Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
      Matrix.one_mul,z.be,pb,z.pp]
    push_cast
    module
  exact f

lemma combine {g : ℝ}
    (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (z : Mark A k t P B) {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef)
    (dims : (m:ℝ)+k*k=k*(r:ℝ)+1+n) (nx : (n:ℝ) ≤ k)
    (eg : g=(r+1)*((k:ℝ)-1-t)) (gp : 1 ≤ g)
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=n) (jk : J A P 1 * K=0)
    (kw : 96/100*g ≤ (J A (1+B-(k:ℂ) • P) 1 * K).trace.re)
    (lo : (FlatRound.T A + (((1/(r:ℝ)):ℝ):ℂ) • (1:FlatIntegral.Big r m)).PosSemidef) :
    False := by
  let M := 1+B-(k:ℂ) • P
  let U := J A M 1
  let e := c*((r:ℝ)*c+3)-1
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  obtain ⟨t1,sl,ck,ce,ec,ee⟩ := parameters (e:=e) hk hr et up dk rfl
  have ep : 0 < e := pos_of_mul_pos_left (show 0 < e*k by linarith) kp.le
  obtain ⟨hi,sq⟩ := interval_data h ha ht hg hc rfl ce
  have poly := flat_observable_product_interval _ _ _ lo hi
  obtain ⟨L,lp,lc,lt,ls⟩ := transported ha ep sq kh kk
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
  have mw := m_floor (M:=M) z hk dk rfl fl
  obtain ⟨ta,tb⟩ := test_bounds hg z (projps kh kk) kt jk lt ls rfl mp mt ip mw poly
  nth_rw 2 [hr] at tb
  have px : 1/(r:ℝ)*(k:ℝ)^2=1 := by rw [← hr,one_div,inv_mul_cancel₀ rp.ne']
  obtain ⟨xa,yb⟩ := scalar_tests kp (Nat.cast_nonneg n) nx (by positivity) px ck ce ec ee
    (show 0 ≤ (U*K).trace.re by change 96/100*g ≤ (U*K).trace.re at kw; linarith) ta tb
  obtain ⟨W,_,wk,wp,we⟩ := gap h ha ht hg hc hr hk z ac et up t1 kh kk kt jk dims
  have le : (r:ℝ)*((k:ℝ)-1-t) ≤ g := by linarith
  have small : energy (1-K-W) ≤ g/512 := by
    apply we.trans
    have p := mul_le_mul_of_nonneg_right sl (show 0 ≤ (r:ℝ)*((k:ℝ)-1-t) from
      mul_nonneg rp.le (by linarith))
    linarith only [p,le]
  have en : energy K ≤ k := by
    rw [energy,kh.eq,kk,kt,Complex.natCast_re]; exact nx
  have sm := mixed_small h ha ht hg hc K kh M mh mp en (by rw [kk]; exact en) ck hk
  have el : energy M ≤ g := by
    unfold M
    rw [FlatDeficit.residual_energy z hr]
    exact le
  have ub := J_left_floor (M:=M) ha hg z hk dk rfl fl
  have q := leak kh kk lp lc wk wp small
  have l := lower (g:=g) kh kk lp lc lt uh ub (by unfold U; linarith only [sm,el])
  exact flat_observable_product_test_arithmetic gp kw xa yb q l
end
end FlatSpill

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_single_code_product_obstruction {r m k : ℕ} (hr : r=k^2) (hk : 1024 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    m+r+1 < k*(r+1) →
    ¬ (FlatRound.T A + (((1/(r:ℝ)):ℝ):ℂ) • (1 : FlatIntegral.Big r m)).PosSemidef := by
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
  have hk' : 1024 ≤ (k:ℝ) := by exact_mod_cast hk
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
  intro hm bad
  obtain ⟨K,kh,kk,kt,jk,kw⟩ := FlatSpill.kernel h ha ht hg hc z ac hr hk rfl sn hm
  have dim : (m:ℝ)+k*k=k*(r:ℝ)+1+n := by exact_mod_cast sn
  have nx : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  have gp : (1:ℝ) ≤ g := by exact_mod_cast (show 1 ≤ g by omega)
  have gr : (g:ℝ)=k*((r:ℝ)+1)-(m+r+1) := by
    have gh : (m:ℝ)+r+1+g=k*((r:ℝ)+1) := by exact_mod_cast gs
    linarith only [gh]
  rw [← gr] at kw
  have fl := flat_observable_single_code_spectral_floor hr (by omega) A c hc ha ht hg hf P ph pp pk (fun i => ⟨a i, ac i⟩)
  change ((k:ℂ) • QUniform.part A P + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:QUniform.Mat r)).PosSemidef at fl
  rw [← z.link] at fl
  exact FlatSpill.combine h ha ht hg hc er hk' z ac rfl q dk fl dim nx eg gp kh kk kt jk kw bad
