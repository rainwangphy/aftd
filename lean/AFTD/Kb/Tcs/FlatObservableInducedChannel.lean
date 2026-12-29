import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableSingleCodeKernelEscape
import AFTD.Kb.Tcs.FlatObservableSingleCodeProductObstruction
import AFTD.Kb.Tcs.FlatObservableSingleCodeSpectralFloor
import AFTD.Kb.Tcs.FlatObservableSpectralRounding
import AFTD.Kb.Tcs.FlatObservableTwoSidedEnergy
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_induced_channel

Topic: quantum   Node: 99dcfd3652cd

Provenance: original. Related work: Original, OP-4066. Derived by applying the anticommutator calculation in flat_observable_single_code_kernel_escape to the matrix of compressed left multiplication. Compare the symmetric tensor test for constant gate fidelity in https://arxiv.org/abs/1102.0948 .

Let r and m be natural numbers, A a family of m traceless Hermitian r by r complex matrices with tr(A_i A_j) equal to the Kronecker delta, and c a real number. Assume that for every complex column x of length r, ∑_i (xᴴ A_i x)² = c(xᴴ x)². Put C_h[i,j]=tr(A_h A_i A_j), T_X[i,j]=tr(A_i X A_j), F_h(X)=∑_{i,j} C_h[j,i] A_i X A_j and V(X)=tr(T_X ∑_h C_h T_X C_h). Write e=c(rc+3)−1 and α=ce(1+e). Then for every complex r by r matrix X one has ∑_h tr(F_h(X) F_h(X))+V(X)=α(tr(X X)+(tr X)²), and for every complex column x of length r one has V(x xᴴ)=α(xᴴ x)².
-/

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset
namespace FlatLift
noncomputable section
open QUniform FlatAction FlatCode FlatFloor FlatFlux
set_option maxHeartbeats 2200000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
variable {r m : ℕ} {A : Fam r m} {c : ℝ}

def wing (A : Fam r m) (X : Mat r) (i : Fin m) : Mat r :=
  ∑ a, ∑ b, FlatRound.coeff A i b a • (A a * X * A b)

def value (A : Fam r m) (X : Mat r) : ℂ :=
  (J A X 1 * FlatSpill.spread A (J A X 1)).trace

def shift (A : Fam r m) (c : ℝ) (X : Mat r) : Mat r :=
  X - part A X + ((c:ℂ) * X.trace / 2) • (1:Mat r)

def rate (r : ℕ) (c : ℝ) : ℝ :=
  let e := c * (r*c + 3) - 1
  c*e*(1+e)

lemma anti_tr (h : flat A c)
    (ht : ∀ i, (A i).trace=0)
    {X : Mat r} (hy : part A X = 0) :
    (∑ i, (anti A X i * anti A X i).trace) =
      2*((c:ℂ)*(r+2)*(X*X).trace+(c:ℂ)*X.trace^2) := by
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
    ← Matrix.sum_mul, QUniform.size h ht, ← avg, eq_sub_of_add_eq (channel h _)]
  rw [hy, sub_zero]
  simp only [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,trace_smul,smul_eq_mul]
  ring




lemma pull_t (A : Fam r m) (X : Mat r) (H : Mat m) :
    (J A X 1 * H).trace = (psi A H * X).trace := by
  have q : (psi A H * X).trace =
      ∑ i, ∑ j, H j i * (A j * A i * X).trace := by
    simp only [psi,Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]
  rw [q, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, FlatFloor.J, Matrix.of_apply, Matrix.mul_one]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [trace_mul_comm _ (A j), ← Matrix.mul_assoc, mul_comm]

lemma eval_t (h : flat A c) (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X : Mat r) :
    psi A (J A X 1) = ((c:ℂ)*(c*r+1)) • X +
      (2*(c:ℂ)-1) • part A X + ((c:ℂ)*(1-c)*X.trace) • (1:Mat r) := by
  have q := congrArg Matrix.conjTranspose (collapse_all h ht hg Xᴴ)
  rw [psi_J]
  simpa only [conjTranspose_sum,conjTranspose_mul,fun i => (ha i).eq,part_star ha,
    conjTranspose_conjTranspose,conjTranspose_add,conjTranspose_smul,Complex.star_def,
    map_mul,map_sub,map_add,map_natCast,Complex.conj_ofReal,map_ofNat,map_one,
    trace_conjTranspose,Complex.conj_conj,conjTranspose_one,Matrix.mul_one] using q

lemma shift_off (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (c : ℝ) (X : Mat r) :
    part A (shift A c X) = 0 := by
  rw [shift,part_add,part_sub,part_proj hg,part_scale]
  simp [show part A 1 = 0 by simp [part,ht]]

lemma factor (h : flat A c) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0)
    (X : Mat r) (i : Fin m) :
    wing A X i = shell A (J A X 1) (A i) +
      (c:ℂ) • anti A (X - part A X + ((c:ℂ)*X.trace/2) • (1:Mat r)) i := by
  have sh : shell A (J A X 1) (A i) = ∑ a, A a * A i * part A (A a * X) := by
    simp only [FlatFlux.shell,FlatFloor.J,Matrix.of_apply,Matrix.mul_one,
      QUniform.part,Matrix.mul_sum,Matrix.mul_smul]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [trace_mul_comm (A b) (A a * X)]
  have wi : (∑ b, part A (A i * A b) * X * A b) = wing A X i := by
    simp only [wing,FlatRound.coeff,Matrix.of_apply,QUniform.part,
      Matrix.sum_mul,Matrix.smul_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [trace_mul_comm (A a) (A i * A b),Matrix.mul_assoc (A i) (A b) (A a)]
  have diag : (∑ b, (A i * A b).trace • (X * A b)) = X * A i := by
    simp [hg,ite_smul]
  have mid : (∑ b, avg A (A i * A b) * X * A b) =
      (c:ℂ) • (A i * avg A X + X * A i) - wing A X i := by
    have term (b : Fin m) : avg A (A i * A b) * X * A b =
        (c:ℂ) • (A i * (A b * X * A b) + (A i * A b).trace • (X * A b)) -
          part A (A i * A b) * X * A b := by
      rw [eq_sub_of_add_eq (QUniform.channel h (A i * A b))]
      simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.add_mul,
        Matrix.one_mul,Matrix.mul_assoc]
    simp only [term,sum_sub_distrib,← Finset.smul_sum,sum_add_distrib]
    rw [wi,diag,← Matrix.mul_sum,← QUniform.avg]
  have swap : (∑ a, A a * A i * avg A (A a * X)) =
      ∑ b, avg A (A i * A b) * X * A b := by
    simp only [QUniform.avg,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_assoc]
    rw [Finset.sum_comm]
  have left : (∑ a, A a * A i * (A a * X)) = avg A (A i) * X := by
    simp only [QUniform.avg,Matrix.sum_mul,Matrix.mul_assoc]
  have right : (∑ a, (A a * X).trace • (A a * A i)) = part A X * A i := by
    simp only [QUniform.part,Matrix.sum_mul,Matrix.smul_mul]
  have expand (a : Fin m) : A a * A i * part A (A a * X) =
      (c:ℂ) • (A a * A i * (A a * X) + (A a * X).trace • (A a * A i)) -
        A a * A i * avg A (A a * X) := by
    have p := QUniform.channel h (A a * X)
    rw [add_comm] at p
    rw [eq_sub_of_add_eq p]
    simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_add,Matrix.mul_one]
  rw [sh]
  simp only [expand,sum_sub_distrib,← Finset.smul_sum,sum_add_distrib]
  rw [left,right,swap,mid,QUniform.diff h ht hg,
    eq_sub_of_add_eq (QUniform.channel h X)]
  simp only [FlatFlux.anti,Matrix.mul_sub,Matrix.sub_mul,Matrix.add_mul,
    Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  module

lemma slot_trace (x : Matrix (Fin r) Unit ℂ) :
    (x*xᴴ).trace = (xᴴ*x) () () := by
  rw [trace_mul_comm]
  simp [Matrix.trace]

lemma slot_product (u v : Matrix (Fin r) Unit ℂ) (s t : Matrix Unit (Fin r) ℂ) :
    (u*s*(v*t)).trace = (u*t).trace * (v*s).trace := by
  have small (P Q : Matrix Unit Unit ℂ) : (P*Q).trace = P.trace * Q.trace := by
    simp [Matrix.trace, Matrix.mul_apply]
  rw [← Matrix.mul_assoc, trace_mul_comm _ t, trace_mul_comm u t,
    trace_mul_comm v s, ← small]
  simp only [Matrix.mul_assoc]

lemma slot_square (x : Matrix (Fin r) Unit ℂ) :
    (x*xᴴ*(x*xᴴ)).trace = (x*xᴴ).trace^2 := by
  rw [slot_product, sq]

lemma rank_one (A : Fam r m) (x : Matrix (Fin r) Unit ℂ) :
    (∑ i, (wing A (x*xᴴ) i * wing A (x*xᴴ) i).trace) =
      (J A (x*xᴴ) 1 * FlatSpill.spread A (J A (x*xᴴ) 1)).trace := by
  let X := x*xᴴ
  let H := J A X 1
  have rect (a b : Fin m) : A a * X * A b = (A a * x) * (xᴴ * A b) := by
    simp only [X, Matrix.mul_assoc]
  have pair (j l a b : Fin m) :
      (A j * X * A l * (A a * X * A b)).trace = H j b * H a l := by
    simp only [H, FlatFloor.J, Matrix.of_apply, Matrix.mul_one, rect]
    exact slot_product _ _ _ _
  have expand (i : Fin m) (Z : Mat r) : (wing A X i * Z).trace =
      ∑ a, ∑ b, FlatRound.coeff A i b a * (A a * X * A b * Z).trace := by
    simp only [wing, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul]
  have right (i a b : Fin m) : (A a * X * A b * wing A X i).trace =
      ∑ j, ∑ l, FlatRound.coeff A i l j * (H j b * H a l) := by
    rw [trace_mul_comm, expand]
    simp only [pair]
  change (∑ i, (wing A X i * wing A X i).trace) =
    (H * FlatSpill.spread A H).trace
  rw [FlatSpill.spread, Matrix.mul_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [expand, ← Matrix.mul_assoc H, ← Matrix.mul_assoc H]
  simp only [right, Finset.mul_sum]
  conv_rhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

lemma wing_sum (h : flat A c) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X : Mat r) :
    let H := J A X 1
    let Y := shift A c X
    let V := psi A H
    (∑ i, (wing A X i * wing A X i).trace) + value A X =
      (c:ℂ)*((V*X).trace + (V*V).trace) +
      4*(c:ℂ)*(c-1)*(V*Y).trace +
      2*(c:ℂ)^3*((r+2)*(Y*Y).trace+Y.trace^2) := by
  intro H Y V
  have term (i : Fin m) :
      (wing A X i * wing A X i).trace =
        (shell A H (A i) * shell A H (A i)).trace +
        2*(c:ℂ)*(shell A H (A i)*anti A Y i).trace +
        (c:ℂ)^2*(anti A Y i*anti A Y i).trace := by
    have f : wing A X i = shell A H (A i) + (c:ℂ) • anti A Y i :=
      factor h ht hg X i
    rw [f]
    simp only [Matrix.add_mul, Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      trace_add,trace_smul,smul_eq_mul]
    rw [trace_mul_comm (anti A Y i) (shell A H (A i))]
    ring
  have yo : part A Y = 0 := shift_off ht hg c X
  have hx : (H*H).trace=(V*X).trace := pull_t A X H
  have f : value A X = (H*FlatSpill.spread A H).trace := rfl
  simp_rw [term]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,shell_norm h hg,
    mixed_shell h ht hg,anti_tr h ht yo,hx,f]
  dsimp only [V]
  ring

lemma identity (h : flat A c) (ha : ∀ i,(A i).IsHermitian) (ht : ∀ i,(A i).trace=0)
    (hg : ∀ i j,(A i*A j).trace=if i=j then 1 else 0) (X : Mat r) :
    (∑ i, (wing A X i * wing A X i).trace) + value A X =
      (rate r c : ℂ) * ((X*X).trace + X.trace^2) := by
  have tr : (part A X).trace = 0 := by simp [part,trace_sum,ht]
  have q : (X * part A X).trace = (part A X * part A X).trace := by
    rw [FlatAction.self X (part A X), part_proj hg]
  have p : (part A X * X).trace = (part A X * part A X).trace :=
    (trace_mul_comm _ _).trans q
  rw [wing_sum h ht hg X]
  rw [eval_t h ha ht hg]
  simp only [rate, shift, Matrix.add_mul, Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,trace_add,trace_sub,
    trace_smul,smul_eq_mul,tr,p,q,trace_one,Fintype.card_fin,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_ofNat]
  ring

end
end FlatLift

open scoped Matrix ComplexConjugate ComplexOrder
open Matrix Finset

theorem flat_observable_induced_channel {r m : ℕ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ) (c : ℝ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
      (c:ℂ) * ((x.conjTranspose * x) () ())^2) :
    (∀ X : Matrix (Fin r) (Fin r) ℂ,
        (∑ i, (FlatLift.wing A X i * FlatLift.wing A X i).trace) + FlatLift.value A X =
          (FlatLift.rate r c : ℂ) * ((X * X).trace + X.trace^2)) ∧
    (∀ x : Matrix (Fin r) Unit ℂ, FlatLift.value A (x*xᴴ) =
        (FlatLift.rate r c : ℂ) * ((xᴴ*x) () ())^2) := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  refine ⟨FlatLift.identity h ha ht hg, fun x => ?_⟩
  have g := FlatLift.identity h ha ht hg (x*xᴴ)
  have h1 : (∑ i, (FlatLift.wing A (x*xᴴ) i * FlatLift.wing A (x*xᴴ) i).trace) =
      FlatLift.value A (x*xᴴ) := FlatLift.rank_one A x
  rw [FlatLift.slot_square,FlatLift.slot_trace,h1] at g
  linear_combination (norm := ring) (1/2:ℂ) * g
