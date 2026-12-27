import AFTD.Prelude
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
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace

/-!
# flat_observable_single_code_tangent_signs

Topic: quantum   Node: 62788f394aca

Provenance: original. Related work: OP-4066. Starting from flat_observable_single_code_spectral_floor and the covariance estimate in flat_observable_single_code_additive_gap. Compare arXiv:2610.36076 on Pauli sets and arXiv:1102.0948 on constant pure-state signal.

Let k, r, m be natural numbers, k ≥ 1024 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Let B be k times the trace projection of P onto the observable span. Let W_ij=k tr(A_i P A_j (I−P)) and V_ij=tr(A_i B A_j). Then either m+r+1=k(r+1) and WVW=0, or m+r+1<k(r+1) and WVW has both positive and negative directions.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSign
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S M : Mat r} {W H N U V : Mat m}


lemma nonnegative_trace (wp : W.PosSemidef) (vp : (W*V*W).PosSemidef) :
    0 ≤ (V*W).trace.re := by
  obtain ⟨D,R,dh,_,wd,rw1,_,_⟩ := FlatFiber.support W wp.1
  have dw : D*W=0 := by
    simpa only [conjTranspose_mul,conjTranspose_zero,dh.eq,wp.1.eq] using
      congrArg Matrix.conjTranspose wd
  have z : W*Rᴴ=1-D := by
    simpa only [conjTranspose_mul,wp.1.eq,conjTranspose_sub,conjTranspose_one,
      dh.eq] using congrArg Matrix.conjTranspose rw1
  have w : (1-D)*W=W := by rw [Matrix.sub_mul,Matrix.one_mul,dw,sub_zero]
  have g := prod_nonneg (vp.mul_mul_conjTranspose_same R) wp
  rw [← Matrix.mul_assoc R (W*V) W,← Matrix.mul_assoc R W V,rw1,Matrix.mul_assoc _ W Rᴴ,
    z,Matrix.mul_assoc _ (1-D),w,Matrix.mul_assoc (1-D) V W,trace_mul_comm (1-D),
    Matrix.mul_assoc V W,Matrix.mul_sub,wd,Matrix.mul_one,sub_zero] at g
  exact g

lemma J_prod (pp : P*P=P) (xp : X*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (Y : Mat r) : J A P Y * J A P X = J A P (X * L * Y) := by
  have co (j : Fin m) : P * part A (P * (A j * X)) = P * (A j * X) * L := by
    have zt : (P * (A j * X)).trace = 0 := by
      calc
        _ = (P * (A j * X) * P).trace := by rw [trace_mul_cycle, pp]
        _ = 0 := by
          rw [Matrix.mul_assoc P, Matrix.mul_assoc (A j), xp, Matrix.mul_zero, Matrix.mul_zero,
            trace_zero]
    rw [col, zt, mul_zero, zero_smul, add_zero]
  ext i j
  calc
    _ = (A i * (P * part A (P * (A j * X))) * Y).trace := by
      rw [Matrix.mul_apply]
      simp only [FlatFloor.J, of_apply, part, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
        Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul, Matrix.mul_assoc]
      exact sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by rw [co]; simp only [FlatFloor.J, of_apply, Matrix.mul_assoc]

lemma J_lin (A : Fam r m) (P : Mat r) (x : ℂ) (X Y : Mat r) :
    J A P (x • X - Y) = x • J A P X - J A P Y := by
  ext i j
  simp only [FlatFloor.J,Matrix.of_apply,Matrix.mul_sub,Matrix.mul_smul,trace_sub,trace_smul,
    Matrix.sub_apply,Matrix.smul_apply]

lemma J_scale (A : Fam r m) (P : Mat r) (x : ℂ) (X : Mat r) :
    J A P (x • X) = x • J A P X := by
  ext i j
  simp only [FlatFloor.J,Matrix.of_apply,Matrix.mul_smul,trace_smul,Matrix.smul_apply]

lemma J_left_pos (ha : ∀ i, (A i).IsHermitian) (p : M.PosSemidef) :
    (J A M 1).PosSemidef := by
  have h := (J_pos ha (Matrix.isHermitian_one (n:=Fin r) (α:=ℂ))
    (Matrix.one_mul _) p).transpose
  have e : (J A 1 M)ᵀ = J A M 1 := by
    ext i j
    simp only [Matrix.transpose_apply,FlatFloor.J,Matrix.of_apply,Matrix.mul_one]
    rw [trace_mul_cycle (A i) M (A j)]
  rwa [e] at h

lemma J_left_energy (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X : Mat r) :
    energy (J A X 1)=∑ i,energy (part A (X*A i)) := by
  apply Complex.ofReal_injective
  rw [ec,Complex.ofReal_sum]
  change (∑ i, ((J A X 1)ᴴ * J A X 1) i i) = _
  refine sum_congr rfl fun i _ => ?_
  rw [ec,← project ha hg,FlatThird.test_part ha (X*A i)]
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,FlatFloor.J,Matrix.of_apply,Matrix.mul_one,
    Complex.star_def,Complex.normSq_eq_conj_mul_self,Matrix.mul_assoc]


lemma J_left_I (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) :
    J A 1 1 = 1 := by
  ext i j
  simp [FlatFloor.J,hg,Matrix.one_apply]

lemma J_left_vars (A : Fam r m) (X Y Z : Mat r) (x : ℂ) :
    J A (X+Y-x • Z) 1 = J A X 1 + J A Y 1 - x • J A Z 1 := by
  ext i j
  simp only [FlatFloor.J,Matrix.of_apply,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul,
    Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,trace_sub,trace_add,trace_smul,
    Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply]

lemma J_left_floor (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (hk : 1024 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (em : M=1+B-(k:ℂ) • P)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef) :
    (J A M 1 + (1/64:ℂ) • (1:Mat m)).PosSemidef := by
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
  have e : J A (M + (1/64:ℂ) • (1:Mat r)) 1 = J A M 1 + (1/64:ℂ) • (1:Mat m) := by
    conv => rhs; rhs; arg 2; rw [← J_left_I hg]
    ext i j
    simp only [FlatFloor.J,Matrix.of_apply,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,
      Matrix.smul_mul,trace_add,trace_smul,Matrix.add_apply,Matrix.smul_apply]
  rw [← e]
  exact J_left_pos ha f

lemma sign_rough (z : Mark A k t P B)
    (hr : (r:ℝ)=(k:ℝ)^2) (rp : 0 < (r:ℝ)) (qe : Q=1-P)
    (el : L=(r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B))
    (av : avg A P = (k:ℂ) • L + (c:ℂ) • P) :
    ((k:ℂ) • J A P Q).trace=(r:ℂ)*t := by
  have rc : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by exact_mod_cast rp.ne')
  have lz : L*P=0 := by
    rw [el,Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,z.be,
      sub_self,smul_zero]
  have lt : L.trace=t := by
    rw [el,trace_smul,trace_sub,z.bt,sub_zero,trace_smul,trace_one,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul,mul_comm (t:ℂ),inv_mul_cancel_left₀ rc]
  rw [trace_smul,J_trace,av,qe,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.mul_sub,Matrix.mul_one,lz,sub_zero,Matrix.mul_sub,Matrix.mul_one,z.pp,
    sub_self,smul_zero,add_zero,trace_smul,lt,smul_eq_mul,smul_eq_mul,
    show (r:ℂ)=(k:ℂ)^2 by exact_mod_cast hr]
  ring

end
end FlatSign

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction FlatFloor Matrix Finset
namespace FlatSign
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

private lemma sign_pair {m : ℕ} (X Y : Mat m) {b : ℝ} (hb : 0 ≤ b)
    (h : energy X * energy Y ≤ b^2) :
    -b ≤ (X*Y).trace.re ∧ (X*Y).trace.re ≤ b := by
  have cs : Complex.normSq (X*Y).trace ≤ energy X * energy Y := by
    simpa [FlatAction.es] using
      (FlatAction.cs (fun _ : Fin 1 => Xᴴ) (fun _ : Fin 1 => Y))
  refine abs_le_of_sq_le_sq' ?_ hb
  rw [sq (X*Y).trace.re]
  exact (Complex.re_sq_le_normSq _).trans (cs.trans h)

lemma sign_force {m : ℕ} {U V W N : Mat m} {G : ℝ}
    (uh : U.IsHermitian) (vh : V.IsHermitian) (wh : W.IsHermitian) (nh : N.IsHermitian)
    (vw : V*W = U*W - N) (wn : W*N = N*W) (ww : W - W*W = N)
    (nh0 : 0 ≤ (N*(1-W)).trace.re)
    (uub : energy U ≤ G) (ulb : 99*G/100 ≤ energy U)
    (uht : energy (U*(1-W)) ≤ G/12) (nt : energy N ≤ G/128)
    (gp : 0 < G) (vwt : -2*G ≤ (V*W).trace.re)
    (upos : (U + (1/64 : ℂ) • (1 : Mat m)).PosSemidef) :
    ¬ (-(W*V*W)).PosSemidef := by
  let H := (1 : Mat m) - W
  change 0 ≤ (N*H).trace.re at nh0
  change energy (U*H) ≤ G/12 at uht
  have whn : W*H = N := by
    unfold H
    rw [Matrix.mul_sub, Matrix.mul_one, ww]
  have uw : U*W = U - U*H := by
    unfold H
    rw [Matrix.mul_sub, Matrix.mul_one, sub_sub_cancel]
  have ux : (U*(U*H)).trace.re ≤ 3*G/10 := by
    refine (sign_pair U (U*H) (b := 3*G/10) (by positivity) ?_).2
    apply (mul_le_mul uub uht (ep _) gp.le).trans
    linarith only [sq_nonneg G]
  have xx : -(G/12) ≤ (U*H*(U*H)).trace.re := by
    refine (sign_pair (U*H) (U*H) (b := G/12) (by positivity) ?_).1
    rw [sq]
    exact mul_le_mul uht uht (ep _) (by positivity)
  have xn (X : Mat m) (ex : energy X ≤ G) :
      -(G/10) ≤ (X*N).trace.re ∧ (X*N).trace.re ≤ G/10 := by
    refine sign_pair X N (by positivity) ?_
    apply (mul_le_mul ex nt (ep _) gp.le).trans
    linarith only [sq_nonneg G]
  have un := (xn U uub).2
  have uhn := (xn (U*H) (by linarith only [uht, gp])).1
  have main : 99*G/100 - 2*(3*G/10) - G/12 ≤ (U*W*(U*W)).trace.re := by
    rw [uw, Matrix.sub_mul U (U*H), Matrix.mul_sub U U (U*H), Matrix.mul_sub (U*H) U (U*H), trace_sub, trace_sub,
      trace_sub, trace_mul_comm (U*H) U, Complex.sub_re, Complex.sub_re, Complex.sub_re]
    rw [energy, uh.eq] at ulb
    linarith only [ulb, ux, xx]
  have cross : (U*W*N).trace.re ≤ G/5 := by
    rw [uw, Matrix.sub_mul, trace_sub, Complex.sub_re]
    linarith only [un, uhn]
  have wv : W*V = W*U - N := by
    simpa only [conjTranspose_mul, conjTranspose_sub, uh.eq, vh.eq, wh.eq, nh.eq]
      using congrArg Matrix.conjTranspose vw
  have big : G/10 ≤ (U*(W*V*W)).trace.re := by
    have e : U*(W*V*W) = U*W*(U*W) - U*W*N := by
      rw [wv, Matrix.sub_mul, ← wn, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [e, trace_sub, Complex.sub_re]
    linarith only [main, cross, gp]
  have small : -2*G - G/10 ≤ (W*V*W).trace.re := by
    have vwh : (V*W*H).trace.re ≤ G/10 := by
      rw [vw, Matrix.sub_mul, Matrix.mul_assoc U, whn, trace_sub, Complex.sub_re]
      exact (sub_le_self _ nh0).trans un
    unfold H at vwh
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at vwh
    rw [← trace_mul_cycle V W W]
    linarith only [vwt, vwh]
  intro bad
  have p := FlatFloor.prod_nonneg upos bad
  have cast : (1/64 : ℂ) = ((1/64 : ℝ) : ℂ) := by norm_num
  rw [cast, Matrix.mul_neg, trace_neg, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
    trace_add, trace_smul, smul_eq_mul, Complex.neg_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at p
  linarith only [p, gp, big, small]

end
end FlatSign

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSign
noncomputable section
open QUniform FlatAction FlatFloor FlatCov
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2400000
set_option maxRecDepth 3400
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

private lemma mix_entries {d : ℕ} (T : Mat d) :
    energy T = ∑ j, ∑ i, Complex.normSq (T i j) := by
  apply Complex.ofReal_injective
  rw [ec]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.star_def,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self]

private lemma mix_number {k G : ℝ} (hk : 1024 ≤ k) (hc : 0 < c)
    (ck : c*k ≤ 1) (gp : 0 ≤ G) :
    c*(2*G + Real.sqrt ((G^2+G^2)*(k+2*k))) ≤ G/12 := by
  have kp : 0 < k := by linarith only [hk]
  have rt : Real.sqrt ((G^2+G^2)*(k+2*k)) ≤ k*G/13 := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ k*G/13)).mpr
    have p : 0 ≤ k*G^2 := by positivity
    linarith only [p,mul_le_mul_of_nonneg_right hk p]
  have bl : 2*G + Real.sqrt ((G^2+G^2)*(k+2*k)) ≤ k*(G/12) := by
    linarith only [rt,gp,mul_le_mul_of_nonneg_right hk gp]
  apply (mul_le_mul_of_nonneg_left bl hc.le).trans
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) ck

private lemma mix_family {k : ℝ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hk : 1024 ≤ k) (ck : c*k ≤ 1)
    (M : Mat r) (mh : M.IsHermitian) (Y : Fam r m)
    (tz : ∀ j, ((Y j)ᴴ*M).trace=0)
    (g1 : (∑ i, ∑ j, Complex.normSq ((Y i)ᴴ*Y j).trace) ≤ k)
    (E : Mat r) (de : E = ∑ i, Y i*(Y i)ᴴ)
    (ee : energy E ≤ 2*k) (em : (E*(M*M)).trace.re ≤ 2*energy M) :
    ∑ j, energy (part A (M*Y j)) ≤ energy M/12 := by
  let Z : Fam r m := fun j => (Y j)ᴴ
  have ze : mass Z = E := by
    simp only [mass,Z,de,conjTranspose_conjTranspose]
  have gr : FlatCov.gram Z (1:Mat r) ≤ k := by
    simpa only [FlatCov.gram,Z,Matrix.mul_one,conjTranspose_conjTranspose] using g1
  have m2p : (M*M).PosSemidef := by
    simpa only [mh.eq] using Matrix.posSemidef_conjTranspose_mul_self M
  have m4 : energy (M*M) ≤ (energy M)^2 := by
    have a := prod_bound m2p (square_bound M mh (energy M) le_rfl)
    have tm : (M*M).trace.re = energy M := by rw [energy,mh.eq]
    rw [tm] at a
    rw [energy,m2p.1.eq,sq]
    exact a
  let X := fun i => M*A i*M
  let V := fun i => applyY Y (A i)
  have ex : ∑ i, energy (X i) ≤ c*((energy M)^2+(energy M)^2) := by
    have eq : ∑ i, energy (X i) = channelE A (M*M) := by
      simp only [energy,channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [X,conjTranspose_mul,mh.eq,(ha i).eq,Matrix.mul_assoc]
      rw [trace_mul_comm M]
      simp only [Matrix.mul_assoc]
    have tr := ec M
    rw [mh.eq] at tr
    have sqtr : Complex.normSq (M*M).trace = (energy M)^2 := by
      rw [← tr,Complex.normSq_ofReal,sq]
    rw [eq,cost h ha hg,sqtr]
    exact (sub_le_self _ (ep (part A (M*M)))).trans
      (mul_le_mul_of_nonneg_left (add_le_add m4 le_rfl) hc.le)
  have ev : ∑ i, energy (V i) ≤ c*(k+2*k) := by
    have one := pair_bound h ha hg Z (Matrix.isHermitian_one (n:=Fin r) (α:=ℂ))
    have me : (mass Z * (1:Mat r) * mass Z * 1).trace.re = energy E := by
      rw [Matrix.mul_one,Matrix.mul_one,← ze,energy,(mass_psd Z).1.eq]
    rw [me,add_comm (energy E),sum_comm] at one
    have up := one.trans (mul_le_mul_of_nonneg_left (add_le_add gr ee) hc.le)
    refine le_trans (le_of_eq ?_) up
    have row (i : Fin m) : energy (V i) =
        ∑ j, ∑ l, ((Y j*A i*(Y j)ᴴ)ᴴ * (Y l*A i*(Y l)ᴴ)).trace.re := by
      unfold energy V applyY
      rw [conjTranspose_sum,Matrix.sum_mul]
      simp only [Matrix.mul_sum,trace_sum,Complex.re_sum]
    simp only [row,channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    simp only [Z,Matrix.mul_one,conjTranspose_mul,conjTranspose_conjTranspose,
      (ha i).eq,Matrix.mul_assoc]
    rw [trace_mul_comm (Y j)]
    simp only [Matrix.mul_assoc]
  have corr : ∑ i, ((X i)ᴴ * V i).trace.re = ∑ j, channelE A (Z j*M) := by
    simp only [V,applyY,channelE,avg,Matrix.sum_mul,Matrix.mul_sum,trace_sum,
      Complex.re_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    simp only [X,Z,conjTranspose_mul,conjTranspose_conjTranspose,mh.eq,(ha i).eq,
      Matrix.mul_assoc]
    rw [trace_mul_comm (A i)]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm ((Y j)ᴴ)]
    simp only [Matrix.mul_assoc]
  have cs := family_bound X V ex ev
  rw [corr,show c*((energy M)^2+(energy M)^2) * (c*(k+2*k)) =
    c^2*(((energy M)^2+(energy M)^2)*(k+2*k)) by ring,
    Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le] at cs
  have col (j : Fin m) : channelE A (Z j*M) =
      c*energy (Z j*M) - energy (part A (M*Y j)) := by
    have t := es (part A (Z j*M))
    rw [part_star ha,conjTranspose_mul,mh.eq] at t
    have z : (Z j)ᴴ = Y j := by simp only [Z,conjTranspose_conjTranspose]
    rw [z] at t
    have u : (Z j*M).trace=0 := tz j
    rw [cost h ha hg,← t,u]
    simp
  simp_rw [col] at cs
  rw [sum_sub_distrib,← mul_sum,hsq Z mh,ze,Matrix.mul_assoc E] at cs
  apply le_trans _ (mix_number hk hc ck (ep M))
  linarith only [cs,mul_le_mul_of_nonneg_left em hc.le]

lemma mixed_small {k : ℕ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (_ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (H : Mat m) (hh : H.IsHermitian)
    (M : Mat r) (mh : M.IsHermitian) (mp : part A M=0)
    (e1 : energy H ≤ k) (e2 : energy (H*H) ≤ k)
    (ck : c*k ≤ 1) (hk : 1024 ≤ (k:ℝ)) :
    energy ((J A M 1)*H) ≤ energy M/12 := by
  let Y : Fam r m := fun l => ∑ i, H i l • A i
  have col (j : Fin m) : (∑ i, (H*Hᴴ) i j • A i) = ∑ l, star (H j l) • Y l := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul, Y,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by rw [mul_comm (H i l)]
  have adj (l : Fin m) : (Y l)ᴴ = ∑ j, star (H j l) • A j := by
    simp only [Y, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, fun i => (ha i).eq]
  let E := psi A (H*H)
  have de : E = ∑ l, Y l * (Y l)ᴴ := by
    have a : H*H=H*Hᴴ := by rw [hh.eq]
    unfold E
    rw [a]
    unfold psi
    simp_rw [col, Matrix.sum_mul, Matrix.smul_mul]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun l _ => by rw [adj, Matrix.mul_sum]; simp only [Matrix.mul_smul]
  have coeff (i l : Fin m) : (A i * Y l).trace = H i l := by
    simp [Y, Matrix.mul_sum, Matrix.trace_sum, hg]
  have gram_eq (i j : Fin m) : ((Y i)ᴴ*Y j).trace = (H*H) i j := by
    have a : H*H=Hᴴ*H := by rw [hh.eq]
    rw [adj,a,Matrix.mul_apply]
    simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,
      coeff,Matrix.conjTranspose_apply]
  have g1 : (∑ i, ∑ j, Complex.normSq ((Y i)ᴴ*Y j).trace) ≤ (k:ℝ) := by
    simp_rw [gram_eq]
    rw [sum_comm,← mix_entries]
    exact e2
  have tz (j : Fin m) : ((Y j)ᴴ*M).trace=0 := by
    have z (i : Fin m) : (A i*M).trace=0 := by
      rw [← part_coeff hg M i,mp,Matrix.mul_zero,trace_zero]
    simp only [adj,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,z,smul_zero,
      sum_const_zero]
  have hp : (H*H).PosSemidef := by
    simpa only [hh.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have epos : E.PosSemidef := psi_pos ha hp
  have upper := FlatCeil.psi_max h ha hg hc (H*H) hp
  have ht2 : (H*H).trace.re ≤ (k:ℝ) := by simpa only [energy,hh.eq] using e1
  have et : E.trace.re ≤ (k:ℝ) := by
    unfold E
    rw [psi_trace hg]
    exact ht2
  have up : 2*c*(H*H).trace.re ≤ 2 := by
    linarith only [ck,mul_le_mul_of_nonneg_left ht2 hc.le]
  have ee : energy E ≤ 2*(k:ℝ) := by
    rw [energy,epos.1.eq]
    apply (prod_bound epos upper).trans
    exact mul_le_mul up et epos.trace_nonneg.1 (by norm_num)
  have em : (E*(M*M)).trace.re ≤ 2*energy M := by
    have m2p : (M*M).PosSemidef := by
      simpa only [mh.eq] using Matrix.posSemidef_conjTranspose_mul_self M
    rw [trace_mul_comm,energy,mh.eq]
    exact (prod_bound m2p upper).trans (mul_le_mul_of_nonneg_right up m2p.trace_nonneg.1)
  have entry (i j : Fin m) : (A i*(M*Y j)).trace = (J A M 1 * H) i j := by
    rw [Matrix.mul_apply]
    simp only [Y,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul,FlatFloor.J,
      Matrix.of_apply,Matrix.mul_one,Matrix.mul_assoc]
    exact sum_congr rfl fun l _ => mul_comm _ _
  have norm (j : Fin m) : energy (part A (M*Y j)) =
      ∑ i, Complex.normSq (A i*(M*Y j)).trace := by
    apply Complex.ofReal_injective
    rw [ec,← project ha hg,FlatThird.test_part ha,Complex.ofReal_sum]
  have res := mix_family h ha hg hc hk ck M mh Y tz g1 E de ee em
  simp_rw [norm,entry] at res
  rw [mix_entries ((J A M 1)*H)]
  exact res

end
end FlatSign

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction FlatFloor FlatPair Matrix Finset
namespace FlatSign
noncomputable section
set_option maxHeartbeats 1750000
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t : ℝ} {P B Q : Mat r}

lemma duality (A : Fam r m) (X : Mat r) (T : Mat m) :
    (J A X 1 * T).trace = (X * psi A T).trace := by
  change (∑ i, ∑ j, (A i * X * A j * 1).trace * T j i) = _
  simp only [Matrix.mul_one, psi, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_mul_cycle' X (A j) (A i), ← Matrix.mul_assoc (A i), mul_comm]

lemma cubic_cap (z : Mark A k t P B) :
    (B*B*B).trace.re ≤ r*t*(t-1) := by
  have h2 : (B*B).trace.re = r*t := by simpa only [energy,z.bh.eq] using z.bn
  have sqp : ((B+1)*(B+1)).PosSemidef := by
    have u := Matrix.posSemidef_conjTranspose_mul_self (B+(1:Mat r))
    rw [conjTranspose_add,conjTranspose_one,z.bh.eq] at u
    exact u
  have bound := prod_nonneg sqp z.neg
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_neg, Matrix.mul_smul, trace_add, trace_neg, trace_smul, trace_one,
    Fintype.card_fin, smul_eq_mul, z.bt, Complex.add_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.natCast_re,
    h2, zero_mul, sub_zero] at bound
  linarith only [bound]

lemma tangent_trace (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (et : t=c*r) (hr : (r:ℝ)=(k:ℝ)^2)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P) (qe : Q=1-P) :
    (r:ℝ) * (J A B 1 * ((k:ℂ) • J A P Q)).trace.re =
      r*(t*(t*(t+3)-r)) - (B*B*B).trace.re := by
  have er : (r:ℂ) = (k:ℂ)^2 := by
    simpa only [Complex.ofReal_natCast, Complex.ofReal_pow] using congrArg Complex.ofReal hr
  have pb : (B * part A P).trace = (t:ℂ)*k := by
    rw [← FlatAction.self, z.bp, z.be, trace_smul, z.pk, smul_eq_mul]
  have all_tr : (k:ℂ) * (B * psi A (J A P 1)).trace = ((t*(t*(t+3)-r):ℝ):ℂ) := by
    rw [psi_all h ha ht hg z.ph z.pk]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, trace_add, trace_smul,
      smul_eq_mul, pb, z.bt, z.be, z.pk]
    rw [et]
    push_cast
    rw [er]
    ring
  have code_tr : (r:ℂ)*(k:ℂ)*(B * psi A (J A P P)).trace = (B*B*B).trace := by
    calc
      _ = (B * ((k:ℂ)^3 • psi A (J A P P))).trace := by
        rw [Matrix.mul_smul, trace_smul, smul_eq_mul, er]
        ring
      _ = _ := by rw [psi_P z ac, ← Matrix.mul_assoc]
  have e : (r:ℂ) * (J A B 1 * ((k:ℂ) • J A P Q)).trace =
      (r:ℂ) * ((t*(t*(t+3)-r):ℝ):ℂ) - (B*B*B).trace := by
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul, duality, qe, psi_sum,
      Matrix.mul_sub, trace_sub, ← all_tr, ← code_tr]
    ring
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.ofReal_re, Complex.sub_re, zero_mul, sub_zero] using congrArg Complex.re e

private lemma sign_arith {x t s b : ℝ} (hx : 64 ≤ x) (tp : 0 < t)
    (dt : 0 ≤ x-1-t)
    (id : x^2*s = x^2*(t*(t*(t+3)-x^2))-b)
    (ub : b ≤ x^2*t*(t-1)) (lb : t*(2*x*(t+1)^2-x^2*(t+3)) ≤ b) :
    -2*(x^2*(x-1-t)) ≤ s ∧ (t+1<x → s<0) := by
  have xp : 0 < x := by linarith only [hx]
  have sp : 0 < x^2 := by positivity
  constructor
  · have le : t*(x+t+1) ≤ 2*x^2 := by
      calc
        _ ≤ x*(2*x) := mul_le_mul (by linarith only [dt]) (by linarith only [dt])
          (by positivity) xp.le
        _ = _ := by ring
    apply le_of_mul_le_mul_left _ sp
    linarith only [id, ub, mul_le_mul_of_nonneg_left le (mul_nonneg sp.le dt)]
  · intro hlt
    have hp : 0 < t*x*(x-(t+1))*((x-2)*(t+1)+x^2) := by
      have h1 : 0 < x-(t+1) := sub_pos.mpr hlt
      have h2 : 0 < x-2 := by linarith only [hx]
      positivity
    apply lt_of_mul_lt_mul_left _ sp.le
    linarith only [id, lb, hp]

lemma tangent_sign (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0) (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (et : t=c*r) (hr : (r:ℝ)=(k:ℝ)^2)
    (tp : 0<t) (hk : 64 ≤ (k:ℝ)) (dt : 0 ≤ (k:ℝ)-1-t)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P) (qe : Q=1-P) :
    -2*((r:ℝ)*((k:ℝ)-1-t)) ≤ (J A B 1 * ((k:ℂ) • J A P Q)).trace.re ∧
      (t+1 < (k:ℝ) → (J A B 1 * ((k:ℂ) • J A P Q)).trace.re < 0) := by
  have eq := tangent_trace h ha ht hg z et hr ac qe
  have hi := cubic_cap z
  have lo := (FlatCode.residual z.bh z.bn z.bt z.ph z.pp z.pk z.be tp z.pos).2
  rw [hr] at eq hi lo ⊢
  exact sign_arith hk tp dt eq hi lo

end
end FlatSign

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSign
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S M : Mat r} {W H N U V : Mat m}


lemma Hbound (wp : W.PosSemidef) (n2 : ((2:ℂ) • W-W*W).PosSemidef)
    (ww : W-W*W=N) (nt : 0 ≤ N.trace.re) (e : (1-W).trace.re ≤ k) :
    energy (1-W) ≤ k ∧ energy ((1-W)*(1-W)) ≤ k ∧ 0 ≤ (N*(1-W)).trace.re := by
  have hh : (1-W)ᴴ=1-W := by rw [conjTranspose_sub,conjTranspose_one,wp.1.eq]
  have h2 : (1-W)*(1-W)=(1-W)-N := by rw [← ww];noncomm_ring
  have a : energy (1-W) ≤ k := by
    rw [energy,hh,h2,trace_sub,Complex.sub_re]
    exact (sub_le_self _ nt).trans e
  have b : ((1:Mat m)-(1-W)*(1-W)).PosSemidef := by
    convert n2 using 1
    rw [show (2:ℂ)=(1+1:ℂ) by norm_num,add_smul,one_smul]
    noncomm_ring
  refine ⟨a,?_,?_⟩
  · have y := (b.conjTranspose_mul_mul_same (1-W)).trace_nonneg.1
    rw [hh,Matrix.mul_sub (1-W) 1 ((1-W)*(1-W)),Matrix.mul_one,Matrix.sub_mul (1-W) ((1-W)*((1-W)*(1-W))),
      trace_sub,Complex.sub_re,Complex.zero_re] at y
    apply le_trans _ a
    rw [energy,energy,conjTranspose_mul,hh,Matrix.mul_assoc _ (1-W) ((1-W)*(1-W))]
    simpa only [Matrix.mul_assoc] using sub_nonneg.mp y
  · have q := (wp.conjTranspose_mul_mul_same (1-W)).trace_nonneg.1
    rw [hh,Matrix.sub_mul,Matrix.one_mul,ww] at q
    exact q

lemma Wfacts (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (z : Mark A k t P B) (qe : Q=1-P) (qh : Q.IsHermitian) (qp : Q*Q=Q)
    (qz : Q*P=0) (ck : c*k ≤ 1) (lz : L*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (lh : (((2*c:ℝ):ℂ) • (1:Mat r) - L).PosSemidef)
    (equation : (k:ℂ)^2 • (Q*L*Q)=(k:ℂ) • Q - S)
    (em : M=1+B-(k:ℂ) • P) (ew : W=(k:ℂ) • J A P Q)
    (en' : N=J A P S) :
    W.PosSemidef ∧ ((2:ℂ) • W-W*W).PosSemidef ∧ W-W*W=N ∧ W*N=N*W ∧
    J A B 1 * W = J A M 1 * W - N := by
  have pq : Q.PosSemidef := by
    simpa only [qh.eq,qp] using Matrix.posSemidef_conjTranspose_mul_self Q
  have ww : W*W = (k:ℂ)^2 • J A P (Q*L*Q) := by
    rw [ew,Matrix.smul_mul,Matrix.mul_smul,smul_smul,pow_two,J_sq z.pp qz col]
  have we : W - W*W=N := by
    rw [ww,← J_scale,equation,J_lin,ew,en']
    abel
  refine ⟨?_,?_,we,?_,?_⟩
  · rw [ew]
    exact (J_pos ha z.ph z.pp pq).smul (Nat.cast_nonneg k)
  · have nn {x:ℝ} (hx:0≤x) : (0:ℂ)≤(x:ℂ) := ⟨hx,rfl⟩
    have kp : 0 ≤ (k:ℝ) := by positivity
    have p : 0 ≤ 2*(k:ℝ)-k^2*(2*c) := by
      linarith only [mul_le_mul_of_nonneg_left ck kp]
    have l2 : (((2:ℂ)*k) • Q - (k:ℂ)^2 • (Q*L*Q)).PosSemidef := by
      convert ((lh.conjTranspose_mul_mul_same Q).smul
        (show 0 ≤ (k:ℂ)^2 from pow_nonneg (Nat.cast_nonneg _) _)).add
          (pq.smul (nn p)) using 1
      simp only [qh.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
        Matrix.smul_mul,qp]
      push_cast
      module
    have st := J_pos ha z.ph z.pp l2
    rw [ww,ew,smul_smul]
    rwa [J_lin,J_scale] at st
  · rw [← we]
    noncomm_ring
  · have wz : Q*L*Q = Q*L*1 := by
      conv => lhs; rhs; rw [qe]
      rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_assoc Q L,lz,Matrix.mul_zero,sub_zero]
    have f : (k:ℂ) • J A P 1 * W = W*W := by
      rw [ww,ew,Matrix.smul_mul,Matrix.mul_smul,smul_smul,J_prod z.pp qz col 1,wz,pow_two]
    rw [em,J_left_vars,J_left_I hg,Matrix.sub_mul,f,Matrix.add_mul,Matrix.one_mul,← we]
    abel

end
end FlatSign

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatSign
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S M : Mat r} {W H N U V : Mat m}


lemma quantitative (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (z : Mark A k t P B) (et : t=c*r) (ed : d=(k:ℝ)-1-t)
    (dp : 0 ≤ d) (dk : d*k ≤ 1) (ck : c*k ≤ 1)
    (em : M=1+B-(k:ℂ) • P) (es' : S=M+(d:ℂ) • (1:Mat r)) (sh : S.IsHermitian) (sp : S*P=0)
    (col : ∀ Y : Mat r, P * part A (P*Y) = (P*Y)*L + ((c:ℂ)*(P*Y).trace) • P)
    (av : avg A P = (k:ℂ) • L + (c:ℂ) • P) (lp : L.PosSemidef)
    (lh : (((2*c:ℝ):ℂ) • (1:Mat r) - L).PosSemidef) :
    energy M=r*d ∧ part A M=0 ∧ energy (J A M 1) ≤ energy M ∧
    99*energy M/100 ≤ energy (J A M 1) ∧ energy (J A P S) ≤ energy M/128 := by
  have u : M.trace=0 := by
    rw [em,trace_sub,trace_add,z.bt,trace_smul,z.pk,trace_one,Fintype.card_fin,
      show (r:ℂ)=(k:ℂ)^2 from by exact_mod_cast hr,smul_eq_mul];ring
  have g : energy M=r*d := by rw [em,ed]; exact FlatDeficit.residual_energy z hr
  have p : part A M=0 := by
    rw [em,part_sub,part_add,z.bp,part_scale,← z.link,show part A 1=0 by simp [part,ht],
      zero_add,sub_self]
  have ef : energy (J A M 1)=c*(t+1)*energy M := by
    rw [J_left_energy ha hg,genR h ha ht hg,p,u,← et]
    simp [energy]
  have kp : 0 < (k:ℝ) := by linarith
  have du : d ≤ 1 := by nlinarith only [dp,dk,hk]
  have tp : 0 < t := by rw [et,hr]; positivity
  have sm : 99/100 ≤ c*(t+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)^2 by positivity)
    have w : (k-2:ℝ)*(k-1) ≤ t*(t+1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) tp.le
    rw [et,hr] at w ⊢
    linarith only [w,kp,mul_le_mul_of_nonneg_right hk kp.le]
  refine ⟨g,p,?_,?_,?_⟩
  · rw [ef]
    exact mul_le_of_le_one_left (ep _) ((mul_le_mul_of_nonneg_left
      (show t+1 ≤ (k:ℝ) by linarith) hc.le).trans ck)
  · rw [ef]
    linarith only [mul_le_mul_of_nonneg_right sm (ep M)]
  · have ei : energy (1:Mat r) = r := by simp [energy]
    have es2 : energy S ≤ 2*energy M := by
      rw [es',diag_cross,g,esc,ei,Complex.normSq_ofReal]
      simp only [conjTranspose_smul,conjTranspose_one,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.one_mul,Matrix.mul_one,trace_smul,u,trace_conjTranspose,star_zero,smul_zero,
        Complex.zero_re,add_zero]
      linarith only [mul_le_mul_of_nonneg_right du (show 0 ≤ r*d by positivity)]
    have a : k*(2*c)^2 ≤ 1/256 := by
      apply le_of_mul_le_mul_right _ kp
      linarith only [hk,pow_le_pow_left₀ (show 0 ≤ c*(k:ℝ) by positivity) ck 2]
    rw [J_energy ha z.ph z.pp sh sp col av]
    apply (mul_le_mul_of_nonneg_left (norm_bound sh lp lh (by positivity)) kp.le).trans
    rw [← mul_assoc]
    linarith only [mul_le_mul a es2 (ep S) (by norm_num)]

lemma result (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (st : (m:ℝ)=t*(r+1)) (z : Mark A k t P B)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (fl : (B + (((1+16/(k:ℝ)):ℝ):ℂ) • (1:Mat r)).PosSemidef)
    (ew : W=(k:ℂ) • J A P (1-P)) (ev : V=J A B 1) :
    (t+1=k ∧ W*V*W=0) ∨
      (t+1<k ∧ ¬ (W*V*W).PosSemidef ∧ ¬ (-(W*V*W)).PosSemidef) := by
  let Q := 1-P
  let L := (r:ℂ)⁻¹ • ((t:ℂ) • (1:Mat r)-B)
  let d := (k:ℝ)-1-t
  let M := 1+B-(k:ℂ) • P
  let S := M+(d:ℂ) • (1:Mat r)
  let N := J A P S
  let U := J A M 1
  have dp : 0 ≤ d := by unfold d;linarith
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr];positivity
  have qh : Q.IsHermitian := by
    change Qᴴ=Q
    simp only [Q,conjTranspose_sub,conjTranspose_one,z.ph.eq]
  have qz : Q*P=0 := by rw [show Q=1-P from rfl,Matrix.sub_mul,Matrix.one_mul,z.pp,sub_self]
  have qp : Q*Q=Q := by
    change Q*(1-P)=Q
    rw [Matrix.mul_sub,Matrix.mul_one,qz,sub_zero]
  obtain ⟨sh,sp,ss,se,st',vis⟩ := supported (S:=S) (Q:=Q) (d:=d) z hr rfl rfl rfl
  obtain ⟨col,av,lp,lh⟩ := column_real (L:=L) h ha z ac hr rp et rfl
  have hk' : 64 ≤ (k:ℝ) := by linarith
  have ck := (real_limits hk' hc (t:=t) (by rw [et,hr]) up).2.1
  have tp : 0 < t := by rw [et]; positivity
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
    rw [Matrix.smul_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,z.be,
      sub_self,smul_zero]
  obtain ⟨wp,w2,ww,wn,vw'⟩ := Wfacts (M:=M) (N:=N) ha hg z rfl qh qp qz ck lz col lh equation rfl ew rfl
  have vw : V*W=U*W-N := by rw [ev];exact vw'
  obtain ⟨eg,mp,eu,lu,nt⟩ :=
    quantitative (M:=M) (d:=d) h ha ht hg hc hr hk z et rfl dp dk ck rfl rfl sh sp col av lp lh
  rcases up.eq_or_lt with e | lt
  · have gz : energy M=0 := by rw [eg,show d=0 by unfold d;linarith,mul_zero]
    have zu : U=0 := by
      by_contra hn
      exact (en hn).not_ge (eu.trans_eq gz)
    have zn : N=0 := by
      by_contra hn
      rw [gz,zero_div] at nt
      exact (en hn).not_ge nt
    left
    refine ⟨e,?_⟩
    rw [Matrix.mul_assoc,vw,zu,zn,Matrix.zero_mul,sub_zero,Matrix.mul_zero]
  have gp : 0 < energy M := by
    rw [eg]
    exact mul_pos rp (by unfold d;linarith)
  have p : (1-W).trace.re ≤ k := by
    rw [trace_sub,trace_one,Fintype.card_fin,ew,sign_rough z hr rp rfl rfl av]
    simp only [Complex.sub_re,Complex.natCast_re,Complex.mul_re,Complex.natCast_im,
      Complex.ofReal_re,zero_mul,sub_zero]
    linarith only [st,up]
  obtain ⟨e1,e2,np⟩ := Hbound wp w2 ww (supported_trace h ht hc z.pk sp st' vis dp) p
  have mh : M.IsHermitian := by
    change Mᴴ=M
    simp [M,z.ph.eq,z.bh.eq]
  have hh : (1-W).IsHermitian := by
    change (1-W)ᴴ=1-W
    rw [conjTranspose_sub,conjTranspose_one,wp.1.eq]
  have one : (1:Mat r).IsHermitian := Matrix.isHermitian_one
  have uh : U.IsHermitian := J_herm ha mh one
  have vh : V.IsHermitian := by rw [ev];exact J_herm ha z.bh one
  have nh : N.IsHermitian := J_herm ha z.ph sh
  have mx := mixed_small h ha ht hg hc _ hh _ mh mp e1 e2 ck hk
  have ts : -2*energy M ≤ (V*W).trace.re ∧ (V*W).trace.re < 0 := by
    rw [ev,ew,eg]
    have s := tangent_sign (Q:=Q) h ha ht hg z et hr tp hk' dp ac rfl
    exact ⟨s.1,s.2 lt⟩
  right
  refine ⟨lt,fun bad => ts.2.not_ge (nonnegative_trace wp bad),?_⟩
  exact sign_force uh vh wp.1 nh vw wn ww np eu lu mx nt gp ts.1
    (J_left_floor ha hg z hk dk rfl fl)
end
end FlatSign

theorem flat_observable_single_code_tangent_signs {r m k : ℕ} (hr : r=k^2) (hk : 1024 ≤ k)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ) (hc : 0 < c)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (P : Matrix (Fin r) (Fin r) ℂ) (ph : P.IsHermitian) (pp : P * P = P) (pk : P.trace = k)
    (hp : ∀ i, ∃ a : ℂ, P * A i * P = a • P) :
    let B := (k:ℂ) • ∑ i, (A i * P).trace • A i
    let W := (k:ℂ) • Matrix.of fun i j => (A i * P * A j * (1-P)).trace
    let V := Matrix.of fun i j => (A i * B * A j * 1).trace
    (m+r+1=k*(r+1) ∧ W*V*W=0) ∨
      (m+r+1<k*(r+1) ∧ ¬ (W*V*W).PosSemidef ∧ ¬ (-(W*V*W)).PosSemidef) := by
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
  have hm : (m:ℝ) ≤ (k:ℝ)^3 := by
    rw [st,er]
    have u := mul_le_mul_of_nonneg_right q (sq_nonneg (k:ℝ))
    nlinarith only [u,q,kp']
  obtain ⟨B,z⟩ := FlatPair.build hr (by omega) hc h ha ht hg (t:=t) rfl ph pp pk hp
  choose a ac using hp
  have f := FlatFloor.floor_result h ha ht hg hc er (by linarith) hm z ac rfl q dk
  have u := FlatSign.result (W:=(k:ℂ) • FlatFloor.J A P (1-P)) (V:=FlatFloor.J A B 1)
    h ha ht hg hc er hk' st z ac rfl q dk f rfl rfl
  rw [z.link] at u
  rcases u with ⟨eq,w⟩ | ⟨lt,w⟩
  · left
    refine ⟨?_,w⟩
    have v : (m:ℝ)+r+1=k*((r:ℝ)+1) := by rw [st,← eq];ring
    exact_mod_cast v
  · right
    refine ⟨?_,w⟩
    have v : (m:ℝ)+r+1<k*((r:ℝ)+1) := by
      linarith only [st,mul_lt_mul_of_pos_right lt (show 0 < (r:ℝ)+1 by positivity)]
    exact_mod_cast v
