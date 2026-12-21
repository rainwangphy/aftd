import AFTD.Prelude
import AFTD.Kb.Tcs.FlatTransversePair
import AFTD.Kb.Tcs.FlatTransverseEnergy
import AFTD.Kb.Tcs.FlatTransverseTraceIdentity
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization
import AFTD.Kb.Tcs.G

/-!
# flat_transverse_jordan_equality

Topic: quantum   Node: 245cc6cb18f7

Provenance: original. Related work: OP-4076, sufficient direction for equality. Reuses the polarization and channel identities from OP-3544. The fixed Pauli support analysis in arXiv:2610.36076 gives the background.

Let r,m be natural numbers, c real and A a family indexed by Fin m of traceless Hermitian complex r by r matrices with trace(Aᵢ Aⱼ)=δᵢⱼ and ∑ᵢ(xᴴ Aᵢ x)²=c(xᴴx)² for every complex column x. Suppose X is a traceless Hermitian complex r by r matrix with trace(Aᵢ X)=0 and trace((Aᵢ Aⱼ+Aⱼ Aᵢ)X)=0 for every i,j. Set Bᵢ=AᵢX+XAᵢ. Then flat_transverse_pair A B c holds, ∑ᵢ Re trace(Bᵢ Bᵢ)=2c(r+2) Re trace(X X) and 4 flat_transverse_energy A B=2c ∑ᵢ Re trace(Bᵢ Bᵢ).
-/

open scoped Matrix
open Matrix Finset
namespace FlatJordan
open QUniform
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
variable {r m : ℕ} {A B : Fam r m} {c : ℝ} {X : Mat r}

lemma exchange (U X : Mat r) : (U * (U*X + X*U) - (U*X + X*U) * U) =
    U*U*X - X*(U*U) := by noncomm_ring

lemma test (U V X : Mat r) :
    (U * (V*X + X*V)).trace = ((U*V + V*U)*X).trace := by
  rw [Matrix.mul_add, Matrix.add_mul,trace_add,trace_add,← Matrix.mul_assoc,
    ← Matrix.mul_assoc U X V, Matrix.trace_mul_comm _ V, Matrix.mul_assoc V U X]

lemma double (U X : Mat r) :
    ((U*X + X*U) * (U*X + X*U)).trace =
    2 * ((U*X)*(U*X + X*U)).trace := by
  have h : (X*U*(U*X+X*U)).trace = (U*X*(U*X+X*U)).trace := by
    have h1 : (X*U*(U*X)).trace = (U*X*(X*U)).trace := trace_mul_comm _ _
    have h2 : (X*U*(X*U)).trace = (U*X*(U*X)).trace := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm X]
      simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add,Matrix.mul_add,trace_add,trace_add,h1,h2,add_comm]
  rw [Matrix.add_mul,trace_add,h,two_mul]

lemma norm_row (U X : Mat r) :
    (U*X*(U*X+X*U)).trace =
    (U*X*U*X).trace + (U*U*(X*X)).trace := by
  rw [Matrix.mul_add,trace_add,← Matrix.mul_assoc,← Matrix.mul_assoc _ X U,
    Matrix.trace_mul_comm _ U]
  simp only [Matrix.mul_assoc]

lemma avg_test (h : flat A c) (Y Z : Mat r) (hy : Y.trace = 0)
    (hz : ∀ i, (A i * Z).trace = 0) :
    (avg A Y * Z).trace = (c:ℂ) * (Y * Z).trace := by
  have g := channel h Y
  rw [hy,zero_smul,add_zero] at g
  rw [eq_sub_of_add_eq g,Matrix.sub_mul,trace_sub,Matrix.smul_mul,trace_smul,
    smul_eq_mul,part,Matrix.sum_mul,trace_sum]
  simp [hz]

lemma response (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hx : ∀ i, (A i * X).trace = 0)
    (ho : ∀ i j, (A i * B j).trace = 0)
    (hb : ∀ i, B i = A i * X + X * A i) :
    2 * (∑ i, ∑ j, (A i * A j * (B i * B j)).trace) =
    (2*(c:ℂ)-1) * ∑ j, (B j * B j).trace := by
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have mid : (∑ i, A i * A j * B i) = avg A (A j) * X + avg A (A j * X) := by
    simp only [avg,Matrix.sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hb,Matrix.mul_add]
    simp only [Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (A _ * A j) (B _) (B j)]
  rw [← trace_sum, ← Matrix.sum_mul,mid,Matrix.add_mul,trace_add,
    avg_test h _ _ (hx j) (fun i => ho i j),QUniform.diff h ht hg,
    Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  have hh : (B j * B j).trace = 2 * (A j * X * B j).trace := by
    rw [hb]; exact double _ _
  rw [hh]
  ring

lemma total (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (h0 : X.trace = 0) (hx : ∀ i, (A i * X).trace = 0)
    (hb : ∀ i, B i = A i * X + X * A i) :
    (∑ i, (B i * B i).trace) = 2 * (c:ℂ) * (r+2) * (X*X).trace := by
  simp_rw [hb,double,norm_row]
  rw [← Finset.mul_sum,sum_add_distrib,← trace_sum,← trace_sum,← Matrix.sum_mul,
    ← Matrix.sum_mul,← avg,avg_test h _ _ h0 hx,QUniform.size h ht,
    Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
  ring
end FlatJordan

theorem flat_transverse_jordan_equality {r m : ℕ} {c : ℝ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i=j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2)
    (X : Matrix (Fin r) (Fin r) ℂ) (hh : X.IsHermitian) (h0 : X.trace = 0)
    (hx : ∀ i, (A i * X).trace = 0)
    (hj : ∀ i j, ((A i * A j + A j * A i) * X).trace = 0) :
    let B := fun i => A i * X + X * A i
    flat_transverse_pair A B c ∧
    (∑ i, (B i * B i).trace.re) = 2*c*(r+2)*(X*X).trace.re ∧
    4 * flat_transverse_energy A B = 2*c*∑ i, (B i * B i).trace.re := by
  intro B
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  have hb (i) : (B i).IsHermitian := by
    change (A i * X + X * A i)ᴴ = _
    rw [conjTranspose_add,conjTranspose_mul,conjTranspose_mul,hh.eq,(ha i).eq,add_comm]
  have ho (i j) : (A i * B j).trace = 0 := (FlatJordan.test _ _ _).trans (hj i j)
  refine ⟨⟨ha,ht,hg,hf,hb,?_,ho,?_⟩,?_,?_⟩
  · intro i
    unfold B
    rw [trace_add,trace_mul_comm X,hx,add_zero]
  · simp only [B,FlatJordan.exchange,sum_sub_distrib,← Matrix.sum_mul,← Matrix.mul_sum,
      QUniform.size h ht,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,sub_self]
  · have e := congrArg Complex.re (FlatJordan.total (B:=B) h ht h0 hx (fun _ => rfl))
    norm_num [Complex.mul_re,Complex.mul_im,Complex.re_sum] at e
    exact e
  · rw [flat_transverse_trace_identity A B ha hb hg ho]
    have e := congrArg Complex.re (FlatJordan.response h ht hg hx ho (fun _ => rfl))
    norm_num [Complex.mul_re,Complex.mul_im,Complex.re_sum] at e
    simp only [Complex.re_sum] at *
    linarith only [e]
