import AFTD.Prelude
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
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.FlatObservableCubicEqualitySquare

/-!
# flat_observable_single_code_kernel_escape

Topic: quantum   Node: c2987fc89d71

Provenance: original. Related work: OP-4066. Compare arXiv:2610.36076 Theorem 2 on Pauli supports, arXiv:1102.0948 Corollary 5 on the symmetric square and the earlier AFTD compression column count. Uses the one-code variance, spectral floor and projected product estimates.

Let k, r, m be natural numbers, k ≥ 1024 and r = k². Let A consist of m traceless Hermitian complex r by r matrices with trace(A i A j) equal to the Kronecker delta. Assume c > 0 and that the sum over i of (xᴴ A i x)² equals c times (xᴴ x)² for every complex column x of length r. Suppose P is a Hermitian projection of trace k such that every P A i P is a scalar multiple of P. Suppose m+r+1<k(r+1). Write J=FlatFloor.J A P 1, the matrix with entries tr(A_i P A_j), and C_l with entries tr(A_l A_i A_j). Then there exist a natural number n and an m by m complex matrix K such that m+k²=kr+1+n, K is Hermitian, K K=K, tr K=n, J K=0, and for every complex m by m matrix Z with J Z=0 we have K Z=Z. In addition they satisfy the strict real inequality k(r+1)−(m+r+1)<4k((c(rc+3)−1)n−Re tr(K FlatSpill.spread(A,K))), where FlatSpill.spread(A,K)=∑_l C_l K C_l.
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatFlux
noncomputable section
open QUniform FlatCode FlatAction FlatPair FlatFloor FlatSign FlatSpill
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200
set_option backward.isDefEq.respectTransparency false
variable {r m k n : ℕ} {A : Fam r m} {c t e : ℝ} {H K L U : Mat m}
  {P B M V X : Mat r}

def shell (A : Fam r m) (H : Mat m) (X : Mat r) :=
  ∑ i, ∑ j, H i j • (A i * X * A j)

def anti (A : Fam r m) (X : Mat r) (i : Fin m) := A i * X + X * A i

lemma anti_sq (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (xh : X.IsHermitian) :
    (∑ i, (anti A X i * anti A X i).trace) =
      2*((c:ℂ)*(r+2)*(X*X).trace+(c:ℂ)*X.trace^2-(energy (part A X):ℂ)) := by
  have term (i : Fin m) :
      (anti A X i * anti A X i).trace =
      2*((A i * X * A i * X).trace + (A i * A i * (X*X)).trace) := by
    have f (Z Y : Mat r) : (Y * Z * (Y * Z)).trace = (Z * Y * (Z * Y)).trace := by
      simp only [Matrix.mul_assoc]
      rw [trace_mul_comm Y,Matrix.mul_assoc,Matrix.mul_assoc]
    have g (Z Y : Mat r) : (Y * Z * (Z * Y)).trace = (Y * Y * (Z * Z)).trace := by
      rw [← Matrix.mul_assoc,trace_mul_comm _ Y]
      simp only [Matrix.mul_assoc]

    simp only [anti,Matrix.add_mul,Matrix.mul_add,trace_add]
    rw [f (A i) X, g X (A i),g (A i) X,trace_mul_comm (X*X) (A i*A i),
      ← Matrix.mul_assoc (A i * X) (A i) X]
    ring
  simp_rw [term]
  rw [← mul_sum, sum_add_distrib, ← trace_sum, ← trace_sum, ← Matrix.sum_mul,
    ← Matrix.sum_mul, size h ht, ← avg, eq_sub_of_add_eq (channel h _)]
  have pr : (part A X * X).trace=(energy (part A X):ℂ) := by
    rw [trace_mul_comm,ec,part_star ha,xh.eq]
    have p := project ha hg X
    rw [part_star ha,xh.eq] at p
    exact p
  simp only [Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_sub,trace_add,trace_smul,smul_eq_mul,pr]
  ring



lemma shell_star (ha : ∀ i, (A i).IsHermitian) (hh : H.IsHermitian)
    (X : Mat r) (xh : X.IsHermitian) : (shell A H X).IsHermitian := by
  show (shell A H X)ᴴ = shell A H X
  simp only [shell,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul,fun i => (ha i).eq,xh.eq,Matrix.mul_assoc]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hh.apply]

lemma shell_cross (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0) :
    (∑ i, shell A H (A i) * A i) = ((c:ℂ)-1) • psi A H ∧
    (∑ i, A i * shell A H (A i)) = ((c:ℂ)-1) • psi A H := by
  have pe : psi A H = ∑ a, ∑ b, H a b • (A a * A b) := by
    simp only [psi,Matrix.sum_mul,Matrix.smul_mul]
    rw [Finset.sum_comm]
  have l (a b : Fin m) :
      (∑ i, A a * A i * A b * A i) = ((c:ℂ)-1) • (A a * A b) := by
    calc
      _ = A a * avg A (A b) := by simp only [avg,Matrix.mul_sum,Matrix.mul_assoc]
      _ = _ := by rw [QUniform.diff h ht hg,Matrix.mul_smul]
  have u (a b : Fin m) :
      (∑ i, A i * (A a * A i * A b)) = ((c:ℂ)-1) • (A a * A b) := by
    calc
      _ = avg A (A a) * A b := by simp only [avg,Matrix.sum_mul,Matrix.mul_assoc]
      _ = _ := by rw [QUniform.diff h ht hg,Matrix.smul_mul]
  simp only [shell,pe,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,
    Finset.smul_sum]
  constructor
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum,l,smul_comm]
  · rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [← Finset.smul_sum,u,smul_comm]


lemma shell_norm (h : flat A c)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0) :
    (∑ i, (shell A H (A i) * shell A H (A i)).trace) =
      (c:ℂ) * ((H*H).trace + (psi A H * psi A H).trace) -
        (H * FlatSpill.spread A H).trace := by
  have sh (X Z : Mat r) : (shell A H X * Z).trace =
      ∑ a, ∑ b, H a b * (A a * X * A b * Z).trace := by
    simp only [shell, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  have ps (X : Mat r) : (psi A H * X).trace =
      ∑ a, ∑ b, H a b * (A a * A b * X).trace := by
    simp only [psi, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
    rw [Finset.sum_comm]
  have ps' (a b : Fin m) : (A a * A b * psi A H).trace =
      ∑ j, ∑ l, H j l * (A a * (A b * A j) * A l).trace := by
    rw [trace_mul_comm, ps]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    rw [trace_mul_comm (A j * A l)]
    simp only [Matrix.mul_assoc]
  have sp (a b : Fin m) :
      (∑ j, ∑ l, H j l * (A a * part A (A b * A j) * A l).trace) =
        FlatSpill.spread A H b a := by
    have tr (j l : Fin m) : (A a * part A (A b * A j) * A l).trace =
        ∑ i, FlatRound.coeff A i b j * FlatRound.coeff A i l a := by
      simp only [part, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
        trace_sum, trace_smul, smul_eq_mul, FlatRound.coeff, Matrix.of_apply]
      refine sum_congr rfl fun i _ => ?_
      rw [← Matrix.mul_assoc (A i) (A l) (A a), trace_mul_cycle (A i) (A l) (A a)]
    simp only [tr, Finset.mul_sum, FlatSpill.spread, Matrix.sum_apply, Matrix.mul_apply,
      Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun l _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    ring
  have first (a b : Fin m) :
      (∑ i, (A a * A i * A b * shell A H (A i)).trace) =
        (c:ℂ) * (H b a + (A a * A b * psi A H).trace) - FlatSpill.spread A H b a := by
    have right (i : Fin m) : (A a * A i * A b * shell A H (A i)).trace =
        ∑ j, ∑ l, H j l * (A a * A i * A b * (A j * A i * A l)).trace := by
      rw [trace_mul_comm, sh]
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      rw [trace_mul_comm (A j * A i * A l)]
    simp_rw [right]
    rw [Finset.sum_comm]
    trans ∑ j, ∑ l, H j l * (A a * avg A (A b * A j) * A l).trace
    · refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [avg, Matrix.sum_mul, trace_sum, Finset.mul_sum,
        Matrix.mul_assoc]
    · have entry (j l : Fin m) : H j l * (A a * avg A (A b * A j) * A l).trace =
          (c:ℂ) * (H j l * (A b * A j).trace * (A a * A l).trace +
            H j l * (A a * (A b * A j) * A l).trace) -
              H j l * (A a * part A (A b * A j) * A l).trace := by
        rw [eq_sub_of_add_eq (QUniform.channel h (A b * A j))]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub, trace_add,
          trace_smul, smul_eq_mul]
        ring
      have diag (a b : Fin m) :
          (∑ j, ∑ l, H j l * (A b * A j).trace * (A a * A l).trace) = H b a := by
        simp [hg, mul_ite]
      simp only [entry, sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib]
      rw [diag, ← ps', sp]
  have bil (Z : Mat m) : (H * Z).trace = ∑ a, ∑ b, H a b * Z b a := by
    simp only [trace, diag_apply, Matrix.mul_apply]
  simp_rw [sh]
  rw [Finset.sum_comm]
  trans ∑ a, ∑ b, H a b * (∑ i, (A a * A i * A b * shell A H (A i)).trace)
  · refine sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  · have term (a b : Fin m) :
        H a b * ((c:ℂ) * (H b a + (A a * A b * psi A H).trace) - FlatSpill.spread A H b a) =
          (c:ℂ) * (H a b * H b a + H a b * (A a * A b * psi A H).trace) -
            H a b * FlatSpill.spread A H b a := by ring
    simp only [first, term, sum_sub_distrib, ← Finset.mul_sum, sum_add_distrib]
    rw [bil, ps, bil]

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

lemma lower_spread (ha : ∀ i, (A i).IsHermitian) (uh : U.IsHermitian)
    (sq : (∑ i, FlatRound.coeff A i * FlatRound.coeff A i)=(e:ℂ) • (1:Mat m))
    (ls : FlatSpill.spread A K=(e:ℂ) • L) :
    e*((K*L).trace.re + (U*L).trace.re - energy U / 4) ≤
      ((K+(1/2:ℂ) • U) * FlatSpill.spread A (K+(1/2:ℂ) • U)).trace.re := by
  have hu : 0 ≤ e * energy U + (U*FlatSpill.spread A U).trace.re := by
    have h := sum_nonneg (s:=univ) fun i _ =>
      spread_anti (FlatRound.coeff A i) (FlatRound.coeff_herm ha i) uh
    rw [sum_add_distrib,← Complex.re_sum,← Complex.re_sum,← trace_sum,← trace_sum,
      ← Matrix.sum_mul,← Matrix.mul_sum,← Matrix.mul_sum,sq,Matrix.mul_smul,
      Matrix.mul_one,Matrix.smul_mul,trace_smul,smul_eq_mul,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    rw [energy,uh.eq]
    exact h
  have cross : (K*FlatSpill.spread A U).trace = (U*FlatSpill.spread A K).trace := by
    simp only [FlatSpill.spread,Matrix.mul_sum,trace_sum]
    exact sum_congr rfl fun i _ => by
      simpa only [Matrix.mul_assoc] using
        trace_mul_comm (K*FlatRound.coeff A i) (U*FlatRound.coeff A i)
  have lin : FlatSpill.spread A (K+(1/2:ℂ) • U) =
      FlatSpill.spread A K + (1/2:ℂ) • FlatSpill.spread A U := by
    simp only [FlatSpill.spread,Matrix.mul_add,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul,
      sum_add_distrib,smul_sum]
  have half : (1/2:ℂ) = ((1/2:ℝ):ℂ) := by norm_num
  rw [lin]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    trace_add,trace_smul,smul_eq_mul,cross,ls,half,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith only [hu]

lemma mixed_shell (h : flat A c) (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0) :
    (∑ i, (shell A H (A i) * anti A X i).trace) =
      2*((c:ℂ)-1)*(psi A H * X).trace := by
  obtain ⟨l,u⟩ := shell_cross (H:=H) h ht hg
  have term (i : Fin m) : (shell A H (A i)*anti A X i).trace =
      (shell A H (A i)*A i*X).trace + (A i*shell A H (A i)*X).trace := by
    rw [anti, Matrix.mul_add, trace_add, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (shell A H (A i)) X, trace_mul_comm _ (A i), Matrix.mul_assoc (A i)]
  simp_rw [term]
  rw [sum_add_distrib,← trace_sum,← trace_sum,← Matrix.sum_mul,← Matrix.sum_mul,l,u,
    Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

lemma shells (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hh : H.IsHermitian) (xh : X.IsHermitian) :
    (H * FlatSpill.spread A H).trace.re ≤ c*(energy H + energy (psi A H)) +
      4*c*(c-1)*(psi A H * X).trace.re +
      2*c^2*(c*(r+2)*energy X + c*X.trace.re^2) := by
  let E := fun i => shell A H (A i) + (c:ℂ) • anti A X i
  have bh (i : Fin m) : (E i).IsHermitian := by
    refine (shell_star ha hh _ (ha i)).add ?_
    change ((c:ℂ) • anti A X i)ᴴ = _
    simp only [anti,conjTranspose_smul,conjTranspose_add,conjTranspose_mul,
      (ha i).eq,xh.eq,Complex.star_def,Complex.conj_ofReal,add_comm]
  have term (i : Fin m) :
      (energy (E i):ℂ) = (shell A H (A i) * shell A H (A i)).trace +
        2*(c:ℂ)*(shell A H (A i) * anti A X i).trace +
        (c:ℂ)^2*(anti A X i * anti A X i).trace := by
    rw [ec,(bh i).eq]
    simp only [E, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,trace_mul_comm (anti A X i) (shell A H (A i))]
    ring
  have form := congrArg (fun f : Fin m → ℂ => ∑ i, f i) (funext term)
  change (∑ i, (energy (E i):ℂ)) = ∑ i, _ at form
  rw [← Complex.ofReal_sum,sum_add_distrib,sum_add_distrib,← mul_sum,
    ← mul_sum, shell_norm h hg, mixed_shell h ht hg, anti_sq h ha ht hg xh] at form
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
    Complex.natCast_re,Complex.natCast_im,Complex.re_ofNat,Complex.im_ofNat,
    xreal,pow_two,mul_zero,zero_mul,add_zero,sub_zero] at f
  have pos : 0 ≤ ∑ i, energy (E i) := sum_nonneg fun i _ => FlatAction.ep _
  linarith only [f,pos,mul_nonneg (sq_nonneg c) (FlatAction.ep (part A X))]


lemma center {p : ℝ} (vh : V.IsHermitian) (vt : V.trace=((r:ℝ)*p:ℝ)) (s : ℝ) :
    let X := V - (s:ℂ) • (1:Mat r)
    X.IsHermitian ∧ X.trace.re=r*(p-s) ∧
    (V*X).trace.re=energy V - s*(r*p) ∧ energy X=energy V-2*s*(r*p)+s^2*r := by
  let X := V - (s:ℂ) • (1:Mat r)
  have xh : X.IsHermitian := by
    change (V - (s:ℂ) • (1:Mat r))ᴴ=_
    simp [X,vh.eq]
  dsimp only
  refine ⟨xh,?_,?_,?_⟩
  · rw [trace_sub,trace_smul,trace_one,Fintype.card_fin,vt]
    simp
    ring
  · rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,trace_sub,trace_smul,vt,energy,vh.eq]
    simp
  · change energy X=_
    rw [energy,xh.eq,energy,vh.eq]
    simp only [X,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,trace_sub,trace_smul,trace_one,Fintype.card_fin,vt,smul_eq_mul,
      Complex.sub_re, Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,
      Complex.natCast_im,Complex.natCast_re,zero_mul,mul_zero,sub_zero]
    ring

lemma quadratic {p : ℝ} (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hh : H.IsHermitian) (trh : H.trace=((r:ℝ)*p:ℝ)) :
    (H * FlatSpill.spread A H).trace.re ≤ c*energy H -
      c*(3-4*c-2*c^2*(r+2))*energy (psi A H-(p:ℂ) • 1) +
      c*(-1+2*c+c^2*(r+1))*(r*p^2) := by
  let V := psi A H
  have vh := psi_herm ha hh
  have vt : V.trace=((r:ℝ)*p:ℝ) := (psi_trace hg H).trans trh
  obtain ⟨xh,xt,cx,ex⟩ := center vh vt (p/2)
  have f := shells h ha ht hg hh xh
  rw [xt,cx,ex] at f
  rw [(center vh vt p).2.2.2]
  linarith only [f]

lemma centered_bias (mh : M.IsHermitian) (mt : M.trace=0)
    (ha : ∀ i, (A i).IsHermitian) (hh : H.IsHermitian) (p : ℝ) :
    3*(J A M 1 * H).trace.re - 9/4*energy M ≤ energy (psi A H-(p:ℂ) • 1) := by
  let Z := psi A H-(p:ℂ) • 1
  have zh : Z.IsHermitian := by change Zᴴ=Z; simp [Z,(psi_herm ha hh).eq]
  have a := FlatAction.ep (Z - ((3/2:ℝ):ℂ) • M)
  rw [energy,conjTranspose_sub,conjTranspose_smul,zh.eq,mh.eq,Complex.star_def,
    Complex.conj_ofReal] at a
  have mz : (M*Z).trace=(J A M 1 * H).trace := by
    rw [duality]
    simp [Z,Matrix.mul_sub,mt]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,trace_sub,
    trace_smul,smul_eq_mul,trace_mul_comm Z M,mz,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at a
  change _ ≤ energy Z
  rw [energy,energy,mh.eq,zh.eq]
  linarith only [a]



lemma tighter {g : ℝ} (kh : K.IsHermitian) (kk : K*K=K)
    (lp : L.PosSemidef) (lc : (1-L).PosSemidef) (lt : L.trace=K.trace)
    (uh : U.IsHermitian) (u0 : (U+(1/64 : ℂ) • (1 : Mat m)).PosSemidef)
    (small : energy (U*K) ≤ g/12) :
    (U*K).trace.re ≤ (U*L).trace.re+(2/3+1/64)*(L.trace.re-(K*L).trace.re)+g/8 := by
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
  have d := pair (K*U+H*U*K) (K-L) (3/4) (by norm_num)
  have p : K*U+H*U*K=U-H*U*H := by unfold H; noncomm_ring
  have f := small_part kh kk uh
  change energy (K*U+H*U*K) ≤ _ at f
  rw [p] at f d
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_assoc (H*U) H K,
    v,Matrix.mul_zero,trace_sub,trace_sub,trace_sub,trace_zero,Complex.sub_re,Complex.sub_re,
    Complex.sub_re,Complex.zero_re] at d
  linarith only [drift kh kk lp lc lt,f,small,l,d]

lemma ker_full {W : Mat m} (kh : K.IsHermitian) (kk : K*K=K)
    (jk : J A P 1*K=0)
    (wh : W.IsHermitian)
    (wp : ((k:ℂ) • J A P 1-W).PosSemidef) (we : energy (1-K-W)<1) :
    ∀ Z : Mat m, J A P 1 * Z=0 → K*Z=Z := by
  intro Z hz
  let Y := Z-K*Z
  have jy : J A P 1 * Y=0 := by
    rw [show Y=Z-K*Z from rfl,Matrix.mul_sub,← Matrix.mul_assoc,jk,hz,Matrix.zero_mul,sub_zero]
  have ky : K*Y=0 := by rw [show Y=Z-K*Z from rfl,Matrix.mul_sub,← Matrix.mul_assoc,kk,sub_self]
  let D := 1-K-W
  let b := (1+energy D)/2
  have bp : 0 ≤ b := by have := FlatAction.ep D; unfold b; linarith
  have bl : b < 1 := by change energy D < 1 at we; unfold b; linarith
  have dh : (-D).IsHermitian := by
    change (-D)ᴴ= -D
    simp [D,kh.eq,wh.eq]
  have bound : energy (-D) ≤ b^2 := by
    have f : energy (-D)=energy D := by simp [energy]
    rw [f]
    unfold b
    linarith only [sq_nonneg (1-energy D)]
  have p := (floor_psd_of_energy _ dh _ bp bound).add wp
  have pr := (p.conjTranspose_mul_mul_same Y).trace_nonneg.1
  have prod : (-D + (b:ℂ) • (1:Mat m) + ((k:ℂ) • J A P 1-W))*Y =
      ((b:ℂ)-1) • Y := by
    simp only [D,Matrix.add_mul,Matrix.neg_mul,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
      ky,jy,smul_zero,sub_smul,one_smul]
    abel
  rw [Matrix.mul_assoc,prod,Matrix.mul_smul,trace_smul,smul_eq_mul,
    ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at pr
  by_contra h
  have yn : Y ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  exact (not_lt_of_ge pr) (mul_neg_of_neg_of_pos (sub_neg.mpr bl) (FlatAction.en yn))

lemma gap_small {x r g t c : ℝ} (hk : 1024 ≤ x) (hr : r=x^2) (et : t=c*r)
    (eg : g=(r+1)*(x-1-t)) (gx : g+2 ≤ x)
    (up : t+1 ≤ x) (dk : (x-1-t)*x ≤ 1) :
    (1-c*x)*(r*(x-1-t)) < 1 := by
  have xp : 0 < x := by linarith
  have rp : 0 < r := by rw [hr]; positivity
  have dl : 0 ≤ x-1-t := by linarith
  have q : x*(1-c*x)=1+(x-1-t) := by rw [et,hr]; ring
  have rle : r*(x-1-t) ≤ g := by linarith
  apply lt_of_mul_lt_mul_left _ xp.le
  rw [← mul_assoc,q]
  linarith only [rle,gx,dk,mul_le_mul_of_nonneg_left (show r*(x-1-t) ≤ x by linarith) dl]



lemma factors {x r c e g t p n : ℝ} (hk : 1024 ≤ x) (hr : r=x^2)
    (up : t+1 ≤ x) (et : t=c*r) (ee : e=c*(r*c+3)-1) (ce : e ≤ c)
    (ck : c*x ≤ 1) (ck0 : 1-c*x ≤ 1/512) (cx : 0 < c)
    (ng : 1 ≤ g) (eg : g=(r+1)*(x-1-t))
    (np : 0 ≤ n) (nx : n ≤ x) (en : r*p=n) :
    99/100 ≤ x*(c*(3-4*c-2*c^2*(r+2))) ∧
    x*(c*(-1+2*c+c^2*(r+1))*(r*p^2)) ≤ g/1000 ∧
    x*(c-e)*n ≤ 1002/1000*g ∧
    99/100 ≤ c*(t+1) ∧ c*(t+1) ≤ 1 := by
  have xp : 0 < x := by linarith
  have rp : 0 < r := by rw [hr]; positivity
  have cu : c ≤ 1/1024 := by
    linarith only [ck,mul_le_mul_of_nonneg_right hk cx.le]
  have csq : c^2 ≤ 1/1024 := by nlinarith only [cx,cu]
  have sp : 0 ≤ x-1-t := by linarith
  have beta : 996/1000 ≤ 3-4*c-2*c^2*(r+2) := by
    linarith only [csq,ce,ee]
  have gamma : -1+2*c+c^2*(r+1) ≤ 1/1024 := by
    linarith only [csq,ce,ee]
  have tt : t+1 ≥ x*(511/512) := by
    linarith only [et,congrArg (fun v : ℝ => c*v) hr,
      mul_le_mul_of_nonneg_right ck0 xp.le]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left beta (mul_nonneg cx.le xp.le),ck0]
  · have uu : r*p^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ rp
      linarith only [congrArg (fun z : ℝ => z^2) en,pow_le_pow_left₀ np nx 2,hr]
    have u := mul_le_mul_of_nonneg_right gamma
      (mul_nonneg (mul_nonneg xp.le cx.le) (mul_nonneg rp.le (sq_nonneg p)))
    linarith only [u,mul_le_mul_of_nonneg_left uu (mul_nonneg xp.le cx.le),ck,ng]
  · have q : (c-e)*x^2=1+2*(x-1-t)*x-(x-1-t)^2 := by
      rw [ee,et,hr]; ring
    have ax : 1024*((x-1-t)*x) ≤ g := by
      linarith only [eg,sp,mul_le_mul_of_nonneg_right hk (mul_nonneg sp xp.le),
        congrArg (fun v : ℝ => v*(x-1-t)) hr]
    linarith only [q,ax,ng,sq_nonneg (x-1-t),
      mul_le_mul_of_nonneg_left nx (mul_nonneg xp.le (sub_nonneg.mpr ce))]
  · linarith only [mul_le_mul_of_nonneg_left tt cx.le,ck0]
  · linarith only [mul_le_mul_of_nonneg_left up cx.le,ck]

lemma quota {x g n c e G u w y q z b f : ℝ}
    (xp : 0 < x) (ng : 1 ≤ g) (eg : 99/100 ≤ e*x) (ck : c*x ≤ 1) (ce : e ≤ c)
    (lb : 98/100*g ≤ u)
    (gl : G ≤ g)
    (kw : 96/100*g ≤ w)
    (bl : 99/100 ≤ x*b) (fu : x*f ≤ g/1000)
    (en : x*(c-e)*n ≤ 1002/1000*g)
    (zb : 3*(w+u/2)-9/4*G ≤ z)
    (l : w ≤ y+(2/3+1/64)*q+g/8)
    (h : e*(n-q+y-u/4) ≤ c*(n+w+u/4)-b*z+f) :
    g < 4*x*(e*q) := by
  by_contra! bad
  have a : q ≤ 26/100*g := by
    by_cases p : 0 ≤ q
    · linarith only [bad,mul_le_mul_of_nonneg_right eg p,ng]
    · linarith
  have wp : 0 ≤ w := by linarith
  have yp : 65/100*g ≤ y := by linarith only [ng,kw,l,a]
  have eu : e*x ≤ 1 := (mul_le_mul_of_nonneg_right ce xp.le).trans ck
  have up : 0 ≤ u := by linarith
  have zp : 0 ≤ z := by linarith
  linarith only [bad,ng,kw,gl,lb,zb,yp,en,fu,mul_le_mul_of_nonneg_left h xp.le,
    mul_le_mul_of_nonneg_right ck wp,mul_le_mul_of_nonneg_right ck up,
    mul_le_mul_of_nonneg_right eu up,mul_le_mul_of_nonneg_right bl zp,
    mul_le_mul_of_nonneg_right eg (show 0 ≤ y by linarith)]



lemma polar_test (h : flat A c) (ha : ∀ i, (A i).IsHermitian)
    (ht : ∀ i, (A i).trace=0)
    (hg : ∀ i j, (A i*A j).trace=if i=j then 1 else 0)
    (mh : M.IsHermitian) (mt : M.trace=0) (mp : part A M=0)
    (ue : U=J A M 1) (uh : U.IsHermitian)
    (kh : K.IsHermitian) (kk : K*K=K) (kt : K.trace=(n:ℂ))
    (sq : (∑ i, FlatRound.coeff A i * FlatRound.coeff A i)=(e:ℂ) • (1:Mat m))
    (ls : FlatSpill.spread A K=(e:ℂ) • L) {p : ℝ} (pn : (r:ℝ)*p=n) :
    ∃ z : ℝ, 3*((U*K).trace.re + energy U/2)-9/4*energy M ≤ z ∧
      e*((K*L).trace.re + (U*L).trace.re - energy U/4) ≤
        c*((n:ℝ)+(U*K).trace.re+energy U/4) - c*(3-4*c-2*c^2*(r+2))*z +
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
      kt,pn,Complex.ofReal_natCast]
  have eu : (U*H).trace.re=(U*K).trace.re+energy U/2 := by
    rw [show H=K+(1/2:ℂ) • U from rfl,Matrix.mul_add,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
      Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      energy,uh.eq]
    ring
  have ke : energy H=n+(U*K).trace.re+energy U/4 := by
    rw [energy,hh.eq,show H=K+(1/2:ℂ) • U from rfl]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_add,
      trace_smul,smul_eq_mul,kk,kt,trace_mul_comm K U,
      show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.add_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,zero_mul,sub_zero,energy,uh.eq]
    ring
  have lo := centered_bias mh mt ha hh p
  rw [← ue,eu] at lo
  refine ⟨_,lo,?_⟩
  have up := quadratic h ha ht hg hh th
  rw [ke] at up
  exact (lower_spread ha uh sq ls).trans up



lemma escape {g : ℝ}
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
    (gx : g+2 ≤ (k:ℝ)) :
    (∀ Z : Mat m, J A P 1 * Z=0 → K*Z=Z) ∧
    g < 4*(k:ℝ)*((c*((r:ℝ)*c+3)-1)*n-(K*FlatSpill.spread A K).trace.re) := by
  let M := 1+B-(k:ℂ) • P
  let U := J A M 1
  let e := c*((r:ℝ)*c+3)-1
  have kp : 0 < (k:ℝ) := by linarith
  have rp : 0 < (r:ℝ) := by rw [hr]; positivity
  obtain ⟨t1,sl,ck,ce,_,ee⟩ := parameters (e:=e) hk hr et up dk rfl
  have ep : 0 < e := pos_of_mul_pos_left (show 0 < e*k by linarith) kp.le
  obtain ⟨_,sq⟩ := interval_data h ha ht hg hc rfl ce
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
  obtain ⟨W,wh,_,wp,we⟩ := gap h ha ht hg hc hr hk z ac et up t1 kh kk kt jk dims
  refine ⟨ker_full kh kk jk wh wp (we.trans_lt (gap_small hk hr et eg gx up dk)),?_⟩
  let p := (n:ℝ)/r
  have pn : (r:ℝ)*p=n := by unfold p; field_simp
  obtain ⟨bl,fu,cn,al,_⟩ := factors hk hr up et rfl ce ck sl hc gp eg (Nat.cast_nonneg n) nx pn
  obtain ⟨v,vb,vu⟩ := polar_test h ha ht hg mh mt mp rfl uh kh kk kt sq ls pn
  have en : energy K ≤ k := by
    rw [energy,kh.eq,kk,kt,Complex.natCast_re]; exact nx
  have sm := mixed_small h ha ht hg hc K kh M mh mp en (by rw [kk]; exact en) ck hk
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
  have ub := J_left_floor (M:=M) ha hg z hk dk rfl fl
  have l := tighter (g:=g) kh kk lp lc lt uh ub (by unfold U; linarith only [sm,el])
  rw [lt,kt,Complex.natCast_re] at l
  have result := quota kp gp ee ck ce ul el kw bl fu cn vb l (by
    rw [sub_sub_cancel]
    exact vu)
  rw [ls,Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  unfold e at result
  linarith only [result]
end
end FlatFlux


open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem flat_observable_single_code_kernel_escape {r m k : ℕ} (hr : r=k^2) (hk : 1024 ≤ k)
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
      (k:ℝ)*(r+1)-(m+r+1) <
        4*(k:ℝ)*((c*((r:ℝ)*c+3)-1)*n-(K*FlatSpill.spread A K).trace.re) := by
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
  intro hm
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
  have gx : (g:ℝ)+2 ≤ k := by exact_mod_cast (show g+2 ≤ k by omega)
  refine ⟨n,K,sn,kh,kk,kt,jk,?_⟩
  rw [← gr]
  exact FlatFlux.escape h ha ht hg hc er hk' z ac rfl q dk fl dim nx eg gp kh kk kt jk kw gx
