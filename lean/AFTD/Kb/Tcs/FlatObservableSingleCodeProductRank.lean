import AFTD.Prelude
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
import AFTD.Kb.Tcs.FlatObservableTripleEnergy
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FlatObservableUnitarySymmetryTrace
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# flat_observable_single_code_product_rank

Topic: quantum   Node: 20f0d7ba1354

Provenance: original. Related work: OP-4066. Continues flat_observable_single_code_tangent_signs by using the centered product-frame estimate in flat_observable_single_code_spectral_floor. Related background on restricted Pauli subsets in arXiv:2610.36076, Theorem 2, and the symmetric-square criterion in arXiv:1102.0948, Corollary 5.

Let k, r, m be natural numbers, k ≥ 1024 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Let B be k times the trace projection of P onto the observable span. Let W_ij=k tr(A_i P A_j (I−P)) and V_ij=tr(A_i B A_j). If m+r+1<k(r+1), then r is strictly less than thirteen times the complex rank of V and strictly less than fourteen times the complex rank of WVW.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatRank
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S M : Mat r} {W H N U V : Mat m}


lemma fourth_bound {G Y e : ℝ}
    (hr : 0 < (r:ℝ)) (_hc : 0 < c) (ck : c^2*r ≤ 1)
    (hY : Y ≤ c*(2*c*G*G + Real.sqrt ((G^2+G^2)*(Y+e))))
    (he : e ≤ Y+G^2/r) (yp : 0 ≤ Y) (ep' : 0 ≤ e) : Y*r ≤ 8*G^2 := by
  by_contra! ctr
  have s := Real.sq_sqrt (show 0 ≤ (G^2+G^2)*(Y+e) by positivity)
  let S := Real.sqrt ((G^2+G^2)*(Y+e))
  have sp : 0 ≤ S := Real.sqrt_nonneg _
  have q : Y*r-2*G^2 ≤ c*r*S := by
    unfold S
    linarith only [mul_le_mul_of_nonneg_right hY hr.le,
      mul_le_mul_of_nonneg_right ck (sq_nonneg G)]
  have a : (Y*r-2*G^2)^2 ≤ (r:ℝ)*((G^2+G^2)*(Y+e)) := by
    calc
      _ ≤ (c*r*S)^2 := pow_le_pow_left₀ (by linarith [sq_nonneg G]) q 2
      _ = (c^2*r)*(r*((G^2+G^2)*(Y+e))) := by
        rw [mul_pow,show S^2=(G^2+G^2)*(Y+e) from s];ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) ck
  have b : e*r ≤ Y*r+G^2 := by
    linarith only [(le_div_iff₀ hr).mp (show e-Y ≤ G^2/r by linarith)]
  have big : 0 < (Y*r-8*G^2)*(Y*r) := mul_pos (by linarith) (by linarith [sq_nonneg G])
  linarith only [big,a,mul_le_mul_of_nonneg_right b (sq_nonneg G),sq_nonneg (G^2)]

lemma mass_control (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0<c) (hc2 : c ≤ 1/2) (hr : 0 < (r:ℝ)) (a : c*(c*r+1) ≤ 1)
    (hh : H.IsHermitian) {G : ℝ} (u : energy H ≤ G) :
    energy (psi A (H*H)) ≤ energy (H*H)+G^2/r := by
  have h2 : (H*H).IsHermitian := by
    change (H*H)ᴴ=H*H
    rw [conjTranspose_mul,hh.eq]
  obtain ⟨ph,pt,b⟩ := psi_bound h ha ht hg hr hc hc2 _ h2
  let E := psi A (H*H)
  let d := energy H/(r:ℝ)
  have tr : (H*H).trace = (energy H:ℂ) := by rw [ec,hh.eq]
  have et : E.trace = (energy H:ℂ) := pt.trans tr
  have eq : (H*H).trace/(r:ℂ) = (d:ℂ) := by unfold d;rw [tr];push_cast;rfl
  rw [eq] at b
  have q : energy (E+((-d:ℝ):ℂ) • (1:Mat r)) ≤ energy (H*H) := by
    rw [Complex.ofReal_neg,neg_smul,← sub_eq_add_neg]
    exact b.trans (mul_le_of_le_one_left (FlatAction.ep _) a)
  have ee : energy (1:Mat r) = r := by simp [energy]
  rw [diag_cross,esc,Complex.normSq_ofReal,ee] at q
  have eh : Eᴴ = E := ph.eq
  simp only [conjTranspose_smul,conjTranspose_one,eh,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,trace_smul,et,Complex.star_def,Complex.conj_ofReal,
    smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at q
  have dr : d*r=energy H := div_mul_cancel₀ _ hr.ne'
  have dg : d*energy H ≤ G^2/r := by
    rw [le_div_iff₀ hr,mul_right_comm,dr,← pow_two]
    exact pow_le_pow_left₀ (FlatAction.ep _) u 2
  change energy E ≤ _
  linarith only [q,congrArg (fun x : ℝ => d*x) dr,dg]

end
end FlatRank

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatRank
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

private lemma mix_family {k e : ℝ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c)
    (M : Mat r) (mh : M.IsHermitian) (Y : Fam r m)
    (tz : ∀ j, ((Y j)ᴴ*M).trace=0)
    (g1 : (∑ i, ∑ j, Complex.normSq ((Y i)ᴴ*Y j).trace) ≤ k)
    (E : Mat r) (de : E = ∑ i, Y i*(Y i)ᴴ)
    (ee : energy E ≤ e) (em : (E*(M*M)).trace.re ≤ 2*c*energy M*energy M) :
    ∑ j, energy (part A (M*Y j)) ≤
      c*(2*c*energy M*energy M + Real.sqrt (((energy M)^2+(energy M)^2)*(k+e))) := by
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
    exact (sub_le_self _ (FlatAction.ep (part A (M*M)))).trans
      (mul_le_mul_of_nonneg_left (add_le_add m4 le_rfl) hc.le)
  have ev : ∑ i, energy (V i) ≤ c*(k+e) := by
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
  rw [corr,show c*((energy M)^2+(energy M)^2) * (c*(k+e)) =
    c^2*(((energy M)^2+(energy M)^2)*(k+e)) by ring,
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
  linarith only [cs,mul_le_mul_of_nonneg_left em hc.le]

lemma fourth (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : 0 < (r:ℝ)) (hc2 : c ≤ 1/2)
    (ck : c^2*r ≤ 1) (a : c*(c*r+1) ≤ 1)
    (M : Mat r) (mh : M.IsHermitian) (mp : part A M=0)
    (H : Mat m) (hh : H.IsHermitian) (he : H=J A M 1)
    (u : energy H ≤ energy M) :
    energy (H*H)*r ≤ 8*(energy M)^2 := by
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
  have g1 : (∑ i, ∑ j, Complex.normSq ((Y i)ᴴ*Y j).trace) ≤ energy (H*H) := by
    simp_rw [gram_eq]
    rw [sum_comm,← mix_entries]
  have tz (j : Fin m) : ((Y j)ᴴ*M).trace=0 := by
    have z (i : Fin m) : (A i*M).trace=0 := by
      rw [← part_coeff hg M i,mp,Matrix.mul_zero,trace_zero]
    simp only [adj,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,z,smul_zero,
      sum_const_zero]
  have hp : (H*H).PosSemidef := by
    simpa only [hh.eq] using Matrix.posSemidef_conjTranspose_mul_self H
  have epos : E.PosSemidef := psi_pos ha hp
  have upper := FlatCeil.psi_max h ha hg hc (H*H) hp
  have ht2 : (H*H).trace.re ≤ energy M := by simpa only [energy,hh.eq] using u
  have up : 2*c*(H*H).trace.re ≤ 2*c*energy M :=
    mul_le_mul_of_nonneg_left ht2 (by positivity)
  have em : (E*(M*M)).trace.re ≤ 2*c*energy M*energy M := by
    have m2p : (M*M).PosSemidef := by
      simpa only [mh.eq] using Matrix.posSemidef_conjTranspose_mul_self M
    rw [energy,mh.eq] at up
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
  have res := mix_family h ha hg hc M mh Y tz g1 E de (le_refl _) em
  simp_rw [norm,entry] at res
  rw [← he,← mix_entries] at res
  exact fourth_bound hr hc ck res (mass_control h ha ht hg hc hc2 hr a hh u) (FlatAction.ep _) (FlatAction.ep _)

end
end FlatRank

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction FlatFloor Matrix Finset
namespace FlatRank
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

lemma rank_force {m k : ℕ} {U V W N P : Mat m} {G : ℝ}
    (uh : U.IsHermitian) (vh : V.IsHermitian) (wh : W.IsHermitian) (nh : N.IsHermitian)
    (vw : V*W=U*W-N) (ph : P.IsHermitian) (pp : P*P=P) (vp : V*P=V)
    (ulb : 99*G/100 ≤ energy U) (uht : energy (U*(1-W)) ≤ G/12)
    (nt : energy N ≤ G/128) (gp : 0<G) (kp : 0<(k:ℝ))
    (ub4 : energy (U*U)*(k:ℝ)^2 ≤ 8*G^2) :
    (k:ℝ)^2 < 13*P.trace.re := by
  let Q := (1 : Mat m) - P
  have qh : Q.IsHermitian := by
    change Qᴴ = Q
    simp only [Q,conjTranspose_sub,conjTranspose_one,ph.eq]
  have qp : Q*Q=Q := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,pp,sub_self,sub_zero]
  have piece (D : Mat m) (dh : D.IsHermitian) (dd : D*D=D) (X : Mat m) :
      energy (X*D) = (Xᴴ*X*D).trace.re := by
    rw [energy,conjTranspose_mul,dh.eq,Matrix.mul_assoc D Xᴴ,trace_mul_comm D,
      ← Matrix.mul_assoc Xᴴ X D,Matrix.mul_assoc (Xᴴ*X) D D,dd]
  have orth (X : Mat m) : energy (X*Q) + energy (X*P) = energy X := by
    have sum : Q+P=1 := sub_add_cancel _ _
    rw [piece Q qh qp,piece P ph pp,← Complex.add_re,← trace_add,← Matrix.mul_add,
      sum,Matrix.mul_one,energy]
  have wv : W*V=W*U-N := by
    simpa only [conjTranspose_mul,conjTranspose_sub,uh.eq,vh.eq,wh.eq,nh.eq]
      using congrArg Matrix.conjTranspose vw
  have vq : V*Q=0 := by
    rw [show Q = 1-P by rfl,Matrix.mul_sub,Matrix.mul_one,vp,sub_self]
  have body : U*Q=((1-W)*U+N)*Q := by
    have e : (1-W)*U+N = U-W*V := by
      rw [wv,Matrix.sub_mul,Matrix.one_mul]
      abel
    rw [e,Matrix.sub_mul,Matrix.mul_assoc W V Q,vq,Matrix.mul_zero,sub_zero]
  have aux : energy ((1-W)*U) ≤ G/12 := by
    simpa only [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,wh.eq,uh.eq]
      using (es (U*(1-W))).trans_le uht
  have small : energy (U*Q) ≤ 2*(G/12+G/128) := by
    rw [body]
    linarith only [orth ((1-W)*U+N),FlatAction.ep (((1-W)*U+N)*P),para ((1-W)*U) N,
      FlatAction.ep ((1-W)*U-N),aux,nt]
  have low : 4*G/5 ≤ (U*U*P).trace.re := by
    have a : 4*G/5 ≤ energy (U*P) := by
      linarith only [ulb,orth U,small,gp]
    rwa [piece P ph pp,uh.eq] at a
  have pe : energy P = P.trace.re := by rw [energy,ph.eq,pp]
  have pn : 0 ≤ P.trace.re := (FlatAction.ep P).trans_eq pe
  have cs : Complex.normSq (U*U*P).trace ≤ energy (U*U)*energy P := by
    simpa [FlatAction.es,uh.eq] using
      (FlatAction.cs (fun _ : Fin 1 => (U*U)ᴴ) (fun _ : Fin 1 => P))
  have cross : (4*G/5)^2 ≤ energy (U*U)*P.trace.re := by
    rw [pe] at cs
    apply (pow_le_pow_left₀ (by positivity) low 2).trans
    rw [sq (U*U*P).trace.re]
    exact (Complex.re_sq_le_normSq _).trans cs
  have pos : 0 < G^2*(k:ℝ)^2 := by positivity
  apply lt_of_mul_lt_mul_left _ (sq_nonneg G)
  linarith only [pos,mul_le_mul_of_nonneg_right cross (sq_nonneg (k:ℝ)),
    mul_le_mul_of_nonneg_right ub4 pn]

end
end FlatRank

open scoped Matrix ComplexConjugate ComplexOrder
open QUniform FlatAction Matrix Finset
namespace FlatRank
noncomputable section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

lemma proj_rank {m : ℕ} (X : Mat m) (xp : X*X=X) : X.trace=(X.rank:ℂ) := by
  have h : IsIdempotentElem X.toLin' := by
    show X.toLin' * X.toLin' = X.toLin'
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, xp]
  have e := (LinearMap.IsIdempotentElem.isProj_range _ h).trace
  rw [Matrix.trace_toLin'_eq, Matrix.toLin'_apply'] at e
  exact e

lemma support {m : ℕ} (V : Mat m) (vh : V.IsHermitian) :
    ∃ P : Mat m, P.IsHermitian ∧ P*P=P ∧ V*P=V ∧ P.trace.re ≤ (V.rank:ℝ) := by
  obtain ⟨H,S,hh,hp,vh0,sv,_,_⟩ := FlatFiber.support V vh
  have pp : (1-H)*(1-H)=1-H := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hp, sub_self, sub_zero]
  refine ⟨1-H, ?_, pp, ?_, ?_⟩
  · show (1-H)ᴴ = 1-H
    rw [conjTranspose_sub, conjTranspose_one, hh.eq]
  · rw [Matrix.mul_sub, Matrix.mul_one, vh0, sub_zero]
  · rw [proj_rank _ pp, Complex.natCast_re, ← sv]
    exact_mod_cast Matrix.rank_mul_le_right S V

lemma rank_tangent {m k : ℕ} (V W : Mat m) (wh : W.IsHermitian)
    (h : energy (1-W) ≤ (k:ℝ)) : V.rank ≤ (W*V*W).rank+2*k := by
  obtain ⟨H,S,hh,hp,wh0,sw,_,_⟩ := FlatFiber.support W wh
  have ws : W*Sᴴ = 1-H := by
    simpa only [conjTranspose_mul, wh.eq, conjTranspose_sub, conjTranspose_one, hh.eq]
      using congrArg (fun X : Mat m => Xᴴ) sw
  have lh : (1-W)ᴴ*H=H := by
    rw [conjTranspose_sub, conjTranspose_one, wh.eq, Matrix.sub_mul, Matrix.one_mul,
      wh0, sub_zero]
  have rh : H*(1-W)=H := by
    simpa only [conjTranspose_mul, hh.eq, conjTranspose_conjTranspose]
      using congrArg (fun X : Mat m => Xᴴ) lh
  have hk : H.rank ≤ k := by
    have e := FlatAction.ep ((1-W)-H)
    rw [energy, conjTranspose_sub, hh.eq, Matrix.sub_mul, Matrix.mul_sub (1-W)ᴴ (1-W) H,
      Matrix.mul_sub H (1-W) H,
      lh, rh, hp, sub_self, sub_zero, trace_sub, Complex.sub_re, proj_rank _ hp,
      Complex.natCast_re] at e
    have le : (H.rank:ℝ) ≤ (k:ℝ) := (sub_nonneg.mp e).trans h
    exact_mod_cast le
  have add (A B : Mat m) : (A+B).rank ≤ A.rank+B.rank := by
    rw [Matrix.rank, Matrix.mulVecLin_add]
    exact (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans
      (Submodule.finrank_add_le_finrank_add_finrank _ _)
  have split : V = H*V + ((1-H)*V*H + S*(W*V*W)*Sᴴ) := by
    have mid : S*(W*V*W)*Sᴴ = (1-H)*V*(1-H) := by
      calc
        S*(W*V*W)*Sᴴ = S*W*V*(W*Sᴴ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [sw, ws]
    have total : H+(1-H)=1 := by abel
    rw [mid, ← Matrix.mul_add, total, Matrix.mul_one, ← Matrix.add_mul, total, Matrix.one_mul]
  calc
    V.rank = (H*V + ((1-H)*V*H + S*(W*V*W)*Sᴴ)).rank := congrArg Matrix.rank split
    _ ≤ (H*V).rank + (((1-H)*V*H).rank + (S*(W*V*W)*Sᴴ).rank) :=
      (add _ _).trans (Nat.add_le_add le_rfl (add _ _))
    _ ≤ k + (k + (W*V*W).rank) := Nat.add_le_add
      ((Matrix.rank_mul_le_left _ _).trans hk)
      (Nat.add_le_add ((Matrix.rank_mul_le_right _ _).trans hk)
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)))
    _ = _ := by omega

end
end FlatRank

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatRank
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign
set_option maxHeartbeats 1900000
set_option maxRecDepth 2900
set_option backward.isDefEq.respectTransparency false
variable {r m k : ℕ} {A : Fam r m} {c t d : ℝ} {P B Q X L S M : Mat r} {W H N U V : Mat m}

lemma rank_result (h : flat A c) (ha : ∀ i,(A i).IsHermitian)
    (ht : ∀ i,(A i).trace=0) (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (hc : 0 < c) (hr : (r:ℝ)=(k:ℝ)^2) (hk : 1024 ≤ (k:ℝ))
    (st : (m:ℝ)=t*(r+1)) (z : Mark A k t P B)
    {a : Fin m → ℂ} (ac : ∀ i, P*A i*P=a i • P)
    (et : t=c*r) (up : t+1 ≤ (k:ℝ)) (dk : ((k:ℝ)-1-t)*k ≤ 1)
    (lt : t+1 < (k:ℝ))
    (ew : W=(k:ℂ) • J A P (1-P)) (ev : V=J A B 1) :
    r < 13*V.rank ∧ r < 14*(W*V*W).rank := by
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
  have hc2 : c ≤ 1/2 := by nlinarith only [hc,hk,ck]
  have ckr : c^2*r ≤ 1 := by
    rw [hr,← mul_pow]
    exact pow_le_one₀ (by positivity) ck
  have aa := (real_limits hk' hc (t:=t) (by rw [et,hr]) up).1
  rw [← hr] at aa
  have fo := fourth h ha ht hg hc rp hc2 ckr aa M mh mp U uh rfl eu
  rw [hr] at fo
  obtain ⟨Z,zh,zp,vz,tr⟩ := FlatRank.support V vh
  have force := rank_force uh vh wp.1 nh vw zh zp vz lu mx nt gp kp fo
  have ar : (r:ℝ) < 13*V.rank := by rw [hr]; linarith only [force,tr]
  have vr : r < 13*V.rank := by exact_mod_cast ar
  have b := rank_tangent V W wp.1 e1
  have nat : 1024 ≤ k := by exact_mod_cast hk
  have er : r = k^2 := by exact_mod_cast hr
  have big : 364*k ≤ r := by rw [er];nlinarith
  exact ⟨vr,by omega⟩

end
end FlatRank

theorem flat_observable_single_code_product_rank {r m k : ℕ} (hr : r=k^2) (hk : 1024 ≤ k)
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
    m+r+1 < k*(r+1) → r < 13*V.rank ∧ r < 14*(W*V*W).rank := by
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
  dsimp only
  intro deficit
  have lt : t+1 < (k:ℝ) := by
    have v : (m:ℝ)+r+1<k*((r:ℝ)+1) := by exact_mod_cast deficit
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (r:ℝ)+1 by positivity)
    linarith only [st,v]
  have u := FlatRank.rank_result (W:=(k:ℂ) • FlatFloor.J A P (1-P)) (V:=FlatFloor.J A B 1)
    h ha ht hg hc er hk' st z ac rfl q dk lt rfl rfl
  rw [z.link] at u
  exact u
