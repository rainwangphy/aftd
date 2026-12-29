import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeKernelEscape
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductObstruction
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableFamilyCovariance
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_dual_energy

Topic: quantum   Node: 6b3f123dd1f6

Provenance: original. Related work: Original, OP-4066. Uses the completed square for the kernel, the channel identity and two-sided energy. Compare https://arxiv.org/abs/1102.0948 on constant pure-state fidelity and https://arxiv.org/abs/2404.06157 on the association scheme setting.

Let A be m traceless Hermitian complex r by r matrices satisfying tr(A_i A_j) equal to the Kronecker delta. Assume c is real, 0<c≤1/16 and 2c+c²(r+1)≤1. For every complex column x of length r suppose the sum over i of (xᴴ A_i x)² equals c times (xᴴ x)². Let M be a traceless Hermitian complex r by r matrix whose projection ∑ tr(A_i M) A_i vanishes. Form U_ij=tr(A_i M A_j), C_l[i,j]=tr(A_l A_i A_j) and S(H)=∑_l C_l H C_l. Write E(X)=Re tr(Xᴴ X). For any Hermitian m by m complex matrix H and real p satisfying tr H=r p, twice Re tr(H U²) plus Re tr(H S(H)) is at most c times (E(H)+E(M)²+3 E(M²)+2(1+c)p E(M)).
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatDual
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign FlatSpill FlatFlux
set_option maxHeartbeats 2400000
set_option maxRecDepth 3800
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e p : ℝ} {H K L U : Mat m}
  {P B M V X : Mat r}

lemma mm_shell (h : flat A c) (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (pm : part A M=0) :
    (∑ i, (shell A H (A i) * (M*A i*M)).trace) =
      (c:ℂ)*(psi A H*(M*M)).trace - (H*(J A M 1 * J A M 1)).trace := by
  have at0 (a : Fin m) : (A a*M).trace=0 := by
    rw [← part_coeff hg M a,pm,Matrix.mul_zero,trace_zero]
  have term (a b : Fin m) :
      (∑ i, (A a * A i * A b * (M*A i*M)).trace) =
      (c:ℂ)*(A a * A b * (M*M)).trace - (J A M 1*J A M 1) b a := by
    have swap : (∑ i, (A a * A i * A b * (M*A i*M)).trace) =
        (A a * avg A (A b*M) * M).trace := by
      simp only [avg,Matrix.mul_sum,Matrix.sum_mul,trace_sum,Matrix.mul_assoc]
    rw [swap,eq_sub_of_add_eq (channel h _),at0,zero_smul,add_zero,
      Matrix.mul_sub,Matrix.sub_mul,trace_sub,Matrix.mul_smul,Matrix.smul_mul,trace_smul,
      Matrix.mul_assoc (A a) (A b*M) M,Matrix.mul_assoc (A b) M M,
      ← Matrix.mul_assoc (A a) (A b),smul_eq_mul]
    congr 1
    rw [Matrix.mul_apply]
    simp only [part,Matrix.mul_sum,Matrix.sum_mul,trace_sum,Matrix.mul_smul,Matrix.smul_mul,
      trace_smul,smul_eq_mul,
      FlatFloor.J,of_apply,Matrix.mul_one]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm (A i) (A b*M),Matrix.mul_assoc (A a) (A i) M,
      trace_mul_comm (A a) (A i * M)]
  have ps (Z : Mat r) : (psi A H * Z).trace =
      ∑ a, ∑ b, H a b * (A a * A b * Z).trace := by
    simp only [psi, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
  have ph (Z : Mat m) : (H*Z).trace = ∑ a, ∑ b, H a b * Z b a := by
    simp [Matrix.trace,Matrix.mul_apply]
  rw [ps,ph]
  simp only [shell,Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul]
  rw [sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum,term]
  ring

lemma mm_anti (h : flat A c) (pm : part A M=0) (mt : M.trace=0) :
    (∑ i, (anti A X i * (M*A i*M)).trace) = 2*(c:ℂ)*(X*(M*M)).trace := by
  have am : avg A M = (c:ℂ) • M := by
    rw [eq_sub_of_add_eq (channel h _),pm,mt,zero_smul,add_zero,sub_zero]
  have term (i : Fin m) : (anti A X i * (M*A i*M)).trace =
      (X * M * (A i * M * A i)).trace + (X * (A i*M*A i) * M).trace := by
    simp only [anti,Matrix.add_mul,trace_add,Matrix.mul_assoc]
    rw [trace_mul_comm (A i) (X*(M*(A i*M)))]
    simp only [Matrix.mul_assoc]
  simp_rw [term]
  rw [sum_add_distrib,← trace_sum,← trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,
    ← Matrix.mul_sum,← avg,am,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    trace_smul,smul_eq_mul,Matrix.mul_assoc]
  ring

lemma mm_sq (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) (mh : M.IsHermitian) :
    (∑ i, ((M*A i*M)*(M*A i*M)).trace).re ≤ c*(energy (M*M) + energy M ^ 2) := by
  have q : (∑ i, ((M*A i*M)*(M*A i*M)).trace).re = FlatCov.channelE A (M*M) := by
    simp only [FlatCov.channelE,avg,Matrix.sum_mul,trace_sum,Complex.re_sum,
      conjTranspose_mul,mh.eq,Matrix.mul_assoc]
    refine sum_congr rfl fun i _ => ?_
    rw [trace_mul_comm M]
    simp only [Matrix.mul_assoc]
  have f := ec M
  rw [mh.eq] at f
  rw [q,FlatCov.cost h ha hg,← f,Complex.normSq_ofReal,sq]
  exact sub_le_self _ (FlatAction.ep _)

lemma full (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hh : H.IsHermitian) (xh : X.IsHermitian)
    (mh : M.IsHermitian) (pm : part A M=0) (mt : M.trace=0) :
    2*(H*(J A M 1*J A M 1)).trace.re + (H * FlatSpill.spread A H).trace.re ≤
      c*(energy H + energy (psi A H)) +
      4*c*(c-1)*(psi A H * X).trace.re +
      2*c^2*(c*(r+2)*energy X + c*X.trace.re^2) +
      2*c*(psi A H * (M*M)).trace.re + 4*c^2*(X*(M*M)).trace.re +
      c*(energy (M*M) + energy M ^ 2) := by
  let E := fun i => shell A H (A i) + (c:ℂ) • anti A X i + M*A i*M
  have bh (i : Fin m) : (E i).IsHermitian := by
    have f : (M*A i*M).IsHermitian := by
      show (M*A i*M)ᴴ=_
      rw [conjTranspose_mul,conjTranspose_mul,mh.eq,(ha i).eq,Matrix.mul_assoc]
    refine ((shell_star ha hh _ (ha i)).add ?_).add f
    change ((c:ℂ) • anti A X i)ᴴ = _
    simp only [anti,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
      (ha i).eq,xh.eq,Complex.star_def,Complex.conj_ofReal,add_comm]
  have term (i : Fin m) :
      (energy (E i):ℂ) = (shell A H (A i) * shell A H (A i)).trace +
        2*(c:ℂ)*(shell A H (A i) * anti A X i).trace +
        (c:ℂ)^2*(anti A X i * anti A X i).trace +
        2*(shell A H (A i) * (M*A i*M)).trace +
        2*(c:ℂ)*(anti A X i * (M*A i*M)).trace +
        ((M*A i*M)*(M*A i*M)).trace := by
    rw [ec,(bh i).eq]
    simp only [E, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,trace_mul_comm (anti A X i) (shell A H (A i)),
      trace_mul_comm (M*A i*M) (shell A H (A i)),trace_mul_comm (M*A i*M) (anti A X i)]
    ring
  have form := congrArg (fun f : Fin m → ℂ => ∑ i, f i) (funext term)
  change (∑ i, (energy (E i):ℂ)) = ∑ i, _ at form
  simp only [← Complex.ofReal_sum,sum_add_distrib,← mul_sum] at form
  rw [shell_norm h hg, mixed_shell h ht hg, anti_sq h ha ht hg xh,mm_shell h hg pm,
    mm_anti h pm mt] at form
  have xreal : X.trace.im = 0 := by
    have w := congrArg Complex.im (trace_conjTranspose X)
    rw [xh.eq,Complex.star_def,Complex.conj_im] at w
    linarith
  have f := congrArg Complex.re form
  rw [← show (energy H:ℂ)=(H*H).trace by rw [ec,hh.eq],
    ← show (energy (psi A H):ℂ)=(psi A H*psi A H).trace by rw [ec,(psi_herm ha hh).eq],
    ← show (energy X:ℂ)=(X*X).trace by rw [ec,xh.eq]] at f
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.add_im,Complex.sub_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
    Complex.natCast_im,Complex.natCast_re,Complex.re_ofNat,Complex.im_ofNat,
    xreal,pow_two,mul_zero,zero_mul,add_zero,sub_zero] at f
  have pos : 0 ≤ ∑ i, energy (E i) := sum_nonneg fun i _ => FlatAction.ep _
  linarith only [f,pos,mul_nonneg (sq_nonneg c) (FlatAction.ep (part A X)),mm_sq h ha hg mh]

lemma aux (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hh : H.IsHermitian) (trh : H.trace=((r:ℝ)*p:ℝ))
    (mh : M.IsHermitian) (pm : part A M=0) (mt : M.trace=0)
    (hc : 0 < c) (sm : c ≤ 1/16) (co : 2*c+c^2*(r+1) ≤ 1) :
    2*(H*(J A M 1*J A M 1)).trace.re + (H * FlatSpill.spread A H).trace.re ≤
      c*(energy H + energy M ^ 2 + 3*energy (M*M) + 2*(1+c)*p*energy M) := by
  let V := psi A H
  have vh := psi_herm ha hh
  have vt : V.trace=((r:ℝ)*p:ℝ) := (psi_trace hg H).trans trh
  obtain ⟨xh,xt,cx,ex⟩ := center vh vt (p/2)
  have z := full h ha ht hg hh xh mh pm mt
  rw [xt,cx,ex] at z
  let D := V-(p:ℂ) • (1:Mat r)
  have de : energy D=energy V-2*p*(r*p)+p^2*r := (center vh vt p).2.2.2
  have vx (s : ℝ) : ((V-(s:ℂ) • (1:Mat r))*(M*M)).trace.re =
      (V*(M*M)).trace.re-s*energy M := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,trace_sub,trace_smul,smul_eq_mul,
      Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      energy,mh.eq]
  have pr := FlatSpill.pair D (M*M) (1/3) (by norm_num)
  have b : 3/4 ≤ 3-4*c-2*c^2*((r:ℝ)+2) := by
    nlinarith only [co,mul_nonneg (sub_nonneg.mpr sm) (show 0≤1/16+c by positivity)]
  have g : c*(-1+2*c+c^2*((r:ℝ)+1))*(r*p^2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith only [co])) (by positivity)
  have dc : 2*(1+2*c)*(D*(M*M)).trace.re ≤
      (3-4*c-2*c^2*((r:ℝ)+2))*energy D + 2*energy (M*M) := by
    rw [show energy (M*M) / (4*(1/3:ℝ)) = 3/4 * energy (M*M) by ring] at pr
    have f := mul_le_mul_of_nonneg_left pr (show 0 ≤ 2*(1+2*c) by positivity)
    have z1 : 2*(1+2*c)*(1/3) ≤ 3-4*c-2*c^2*((r:ℝ)+2) := by linarith only [sm,b]
    have z2 : 2*(1+2*c)*(3/4) ≤ 2 := by linarith only [sm]
    linarith only [f,mul_le_mul_of_nonneg_right z1 (FlatAction.ep D),
      mul_le_mul_of_nonneg_right z2 (FlatAction.ep (M*M))]
  change 2*(1+2*c)*((V-(p:ℂ) • (1:Mat r))*(M*M)).trace.re ≤ _ at dc
  rw [vx,de] at dc
  rw [vx (p/2)] at z
  dsimp only [V] at dc z
  linarith only [z,g,mul_le_mul_of_nonneg_left dc hc.le]

end
end FlatDual

open QUniform FlatAction

theorem flat_observable_dual_energy {r m : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ)
    (hc : 0 < c) (sm : c ≤ 1/16) (co : 2*c+c^2*(r+1) ≤ 1)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2)
    (M : Mat r) (mh : M.IsHermitian) (mt : M.trace=0) (pm : part A M=0)
    (H : Mat m) (hh : H.IsHermitian) (p : ℝ) (trh : H.trace=((r:ℝ)*p:ℝ)) :
    let U := FlatFloor.J A M 1
    2*(H*(U*U)).trace.re + (H * FlatSpill.spread A H).trace.re ≤
      c*(energy H + energy M ^ 2 + 3*energy (M*M) + 2*(1+c)*p*energy M) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  exact FlatDual.aux h ha ht hg hh trh mh pm mt hc sm co
