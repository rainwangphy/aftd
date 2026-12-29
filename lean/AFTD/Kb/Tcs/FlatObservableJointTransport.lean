import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableDualEnergy
import AFTD.Kb.Tcs.FlatObservableSingleCodeKernelEscape
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductObstruction
import AFTD.Kb.Tcs.FlatObservableSpectralRounding
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_joint_transport

Topic: quantum   Node: 45a294b990a6

Provenance: original. Related work: Original, OP-4066. Uses the completed square for the kernel, the channel identity and two-sided energy. Compare https://arxiv.org/abs/1102.0948 on constant pure-state fidelity and https://arxiv.org/abs/2404.06157 on the association scheme setting.

Let r be a positive integer, m a natural number and A a family of m traceless Hermitian complex r by r matrices with tr(A_i A_j) equal to the Kronecker delta. Let 0<c≤1/16 and 2c+c²(r+1)≤1. For every complex column x of length r assume the sum over i of (xᴴ A_i x)² equals c times (xᴴ x)². Take a traceless Hermitian complex r by r matrix M with ∑ tr(A_i M) A_i=0 and any Hermitian complex m by m matrix K. Put U_ij=tr(A_i M A_j), C_l[i,j]=tr(A_l A_i A_j), Y=∑_l C_l K C_l + U² and p=(c Re tr K+Re tr Y)/(2cr). Write E(X)=Re tr(Xᴴ X). Then E(Y)+2c Re tr(K U²) is at most c² times (E(K)+2(E(M)²+3 E(M²)+2(1+c)p E(M))).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatBlend
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign FlatSpill FlatFlux
set_option maxHeartbeats 2400000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e p : ℝ} {H K L U : Mat m}
  {P B M V X : Mat r}

private lemma spread_anti (Z : Mat m) (zh : Z.IsHermitian) (uh : U.IsHermitian) :
    0 ≤ (U*(Z*Z)*U).trace.re + (U*(Z*U*Z)).trace.re := by
  have a : ((Z*U)*(Z*U)).trace = ((U*Z)*(U*Z)).trace := by
    rw [Matrix.mul_assoc,trace_mul_comm Z]
    simp only [Matrix.mul_assoc]
  have b : ((Z*U)*(U*Z)).trace = ((U*Z)*(Z*U)).trace := trace_mul_comm _ _
  have h := FlatAction.ep (Z*U+U*Z)
  rw [energy,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,zh.eq,uh.eq,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,trace_add,a,b] at h
  simp only [Complex.add_re,Matrix.mul_assoc] at h ⊢
  linarith only [h]


lemma costs (ha : ∀ i, (A i).IsHermitian) (uh : U.IsHermitian)
    (sq : (∑ i, FlatRound.coeff A i * FlatRound.coeff A i)=(e:ℂ) • (1:Mat m))
    (ce : e ≤ c) :
    0 ≤ c * energy U + (U*FlatSpill.spread A U).trace.re := by
  have hu : 0 ≤ e * energy U + (U*FlatSpill.spread A U).trace.re := by
    have h := sum_nonneg (s:=univ) fun i _ =>
      spread_anti (FlatRound.coeff A i) (FlatRound.coeff_herm ha i) uh
    rw [sum_add_distrib,← Complex.re_sum,← Complex.re_sum,← trace_sum,← trace_sum,
      ← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.mul_sum,sq,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    rw [energy,uh.eq]
    exact h
  linarith only [hu,mul_le_mul_of_nonneg_right ce (FlatAction.ep U)]

lemma swap (A : Fam r m) (K U : Mat m) :
    (K*FlatSpill.spread A U).trace = (U*FlatSpill.spread A K).trace := by
  simp only [FlatSpill.spread,Matrix.mul_sum,trace_sum]
  exact sum_congr rfl fun i _ => by
    simpa only [Matrix.mul_assoc] using
      trace_mul_comm (K*FlatRound.coeff A i) (U*FlatRound.coeff A i)

lemma adj (ha : ∀ i, (A i).IsHermitian) (kh : K.IsHermitian) :
    (FlatSpill.spread A K).IsHermitian := by
  change (FlatSpill.spread A K)ᴴ=_
  simp only [FlatSpill.spread,conjTranspose_sum,conjTranspose_mul,
    fun i => (FlatRound.coeff_herm ha i).eq,kh.eq,Matrix.mul_assoc]

lemma transfer (ha : ∀ i, (A i).IsHermitian) (kh : K.IsHermitian)
    (hh : H.IsHermitian) (hc : 0<c) (ce : e ≤ c)
    (sq : (∑ i, FlatRound.coeff A i * FlatRound.coeff A i)=(e:ℂ) • (1:Mat m))
    (he : ((2*c:ℝ):ℂ) • H = (c:ℂ) • K + (FlatSpill.spread A K + U*U))
    {F : ℝ} (up : 2*(H*(U*U)).trace.re + (H*FlatSpill.spread A H).trace.re ≤
      c*(energy H+F)) :
    energy (FlatSpill.spread A K + U*U) + 2*c*(K*(U*U)).trace.re ≤
      c^2*(energy K+2*F) := by
  have q := costs ha (hh.sub kh) sq ce
  have lin : FlatSpill.spread A (H-K) =
      FlatSpill.spread A H - FlatSpill.spread A K := by
    simp only [FlatSpill.spread,Matrix.mul_sub,Matrix.sub_mul,sum_sub_distrib]
  rw [lin] at q
  simp only [energy,conjTranspose_sub,hh.eq,kh.eq,Matrix.sub_mul,Matrix.mul_sub,
    trace_sub,Complex.sub_re,swap A K H,trace_mul_comm K H] at q
  have left (T : Mat m) : 2*c*(T*H).trace.re =
      c*(T*K).trace.re+((T*FlatSpill.spread A K).trace.re+(T*(U*U)).trace.re) := by
    have a := congrArg (fun Y => (T*Y).trace.re) he
    simpa only [Matrix.mul_smul,trace_smul,smul_eq_mul,Matrix.mul_add,trace_add,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using a
  have b := left K
  rw [trace_mul_comm K H] at b
  rw [energy,hh.eq] at up
  have g : 2*c*(H*H).trace.re-2*c*(H*K).trace.re+(K*(U*U)).trace.re ≤ c*F := by
    linarith only [up,b,left H,q]
  have s : FlatSpill.spread A K + U*U = ((2*c:ℝ):ℂ) • H - (c:ℂ) • K :=
    by rw [he]; abel
  rw [s]
  simp only [energy,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    hh.eq,kh.eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,trace_mul_comm K H]
  linarith only [mul_le_mul_of_nonneg_left g hc.le]

end
end FlatBlend

open QUniform FlatAction

theorem flat_observable_joint_transport {r m : ℕ} (hr : 0 < r)
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ)
    (hc : 0 < c) (sm : c ≤ 1/16) (co : 2*c+c^2*(r+1) ≤ 1)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (M : Mat r) (mh : M.IsHermitian) (mt : M.trace=0) (pm : part A M=0)
    (K : Mat m) (kh : K.IsHermitian) :
    let U := FlatFloor.J A M 1
    let Y := FlatSpill.spread A K + U*U
    let p := (c*K.trace.re+Y.trace.re)/(2*c*r)
    energy Y + 2*c*(K*(U*U)).trace.re ≤
      c^2*(energy K+2*(energy M^2+3*energy (M*M)+2*(1+c)*p*energy M)) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  let e := c*((r:ℝ)*c+3)-1
  have ce : e ≤ c := by unfold e; nlinarith only [co,sq_nonneg c]
  have sq := (FlatSpill.interval_data h ha ht hg hc rfl ce).2
  let U := FlatFloor.J A M 1
  have uh : U.IsHermitian := FlatFloor.J_herm ha mh Matrix.isHermitian_one
  have uh2 : (U*U).IsHermitian := by
    show (U*U)ᴴ=_
    rw [conjTranspose_mul,uh.eq]
  let Y := FlatSpill.spread A K + U*U
  let p := (c*K.trace.re+Y.trace.re)/(2*c*r)
  let H := (((2*c:ℝ):ℂ)⁻¹) • ((c:ℂ) • K + Y)
  have yh : Y.IsHermitian := (FlatBlend.adj ha kh).add uh2
  have hh : H.IsHermitian := by
    show Hᴴ=H
    simp only [H,conjTranspose_smul,conjTranspose_add,kh.eq,yh.eq,
      Complex.star_def,map_inv₀,Complex.conj_ofReal]
  have nz : ((2*c:ℝ):ℂ) ≠ 0 := by exact_mod_cast (show 2*c ≠ 0 by positivity)
  have he : ((2*c:ℝ):ℂ) • H = (c:ℂ) • K + Y := smul_inv_smul₀ nz _
  have trh : H.trace = ((r*p:ℝ):ℂ) := by
    have f := congrArg (fun Z => Matrix.trace Z |>.re) he
    simp only [trace_add,trace_smul,smul_eq_mul,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero] at f
    apply Complex.ext
    · rw [Complex.ofReal_re]
      unfold p
      field_simp
      linarith only [f]
    · have w := congrArg Complex.im (trace_conjTranspose H)
      rw [hh.eq,Complex.star_def,Complex.conj_im] at w
      rw [Complex.ofReal_im]
      linarith only [w]
  have up := flat_observable_dual_energy A c hc sm co ha ht hg hf M mh mt pm H hh p trh
  exact FlatBlend.transfer ha kh hh hc ce sq he
    (F:=energy M^2+3*energy (M*M)+2*(1+c)*p*energy M)
    (by dsimp only at up; linarith only [up])
