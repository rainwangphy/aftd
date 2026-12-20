import AFTD.Prelude
import AFTD.Kb.Tcs.QubitSphericalCommutatorEnergy
import AFTD.Kb.Tcs.QubitSphericalPolarization

/-!
# flat_observable_triple_energy

Topic: quantum   Node: 993aaf8c4cea

Provenance: helper lemma. Triple trace calculation for OP-4066, using the channel and trace identities in qubit_spherical_commutator_energy.

Let A be m traceless Hermitian complex r by r matrices with trace(A i times A j) equal to the Kronecker delta. Suppose that for some real c, for every complex column x of length r the sum over i of (xᴴ A i x)² equals c times (xᴴ x)². For any natural r and m, m = c(r+1)r and, for each fixed i, the sum over all ordered pairs j,k of the squared modulus of trace(A k A i A j) equals rc² + 3c − 1.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace FlatThird
open QUniform
set_option maxHeartbeats 1200000
variable {r m : ℕ} {A : QUniform.Fam r m} {c : ℝ}

lemma test_part (ha : ∀ i, (A i).IsHermitian) (X : QUniform.Mat r) :
    (Xᴴ * part A X).trace = ∑ k, (Complex.normSq (A k * X).trace : ℂ) := by
  rw [part,Matrix.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.normSq_eq_conj_mul_self,mul_comm]
  have e : conj (A k * X).trace = (Xᴴ * A k).trace := by
    rw [← Complex.star_def,← Matrix.trace_conjTranspose,conjTranspose_mul,(ha k).eq]
  rw [e]

lemma sandwich (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0) (i : Fin m) :
    (∑ j, (A j * A i * avg A (A i * A j)).trace) = ((c:ℂ)-1)^2 := by
  have swap (j k : Fin m) :
      (A j * A i * (A k * (A i * A j) * A k)).trace =
        ((A j * A k * A j) * (A i * A k * A i)).trace := by
    calc
      _ = ((A j * A i * A k * A i) * (A j * A k)).trace := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  simp only [avg,Matrix.mul_sum,Matrix.trace_sum,swap]
  rw [sum_comm]
  have row (k : Fin m) :
      (∑ j, (A j * A k * A j * (A i * A k * A i)).trace) =
        ((c:ℂ)-1) * (A i * (A k * A i * A k)).trace := by
    rw [← Matrix.trace_sum,← Matrix.sum_mul,← avg, QUniform.diff h ht hg,Matrix.smul_mul,
      Matrix.trace_smul,smul_eq_mul, Matrix.trace_mul_comm (A k)]
    simp only [Matrix.mul_assoc]
  simp_rw [row]
  rw [← mul_sum,← Matrix.trace_sum,← Matrix.mul_sum,← avg,QUniform.diff h ht hg,
    Matrix.mul_smul, Matrix.trace_smul,smul_eq_mul,hg,if_pos rfl,mul_one,sq]

lemma signal (h : flat A c) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0) (i : Fin m) :
    (∑ j, (A j * A i * (A i * A j + (A i * A j).trace • 1)).trace) =
      (c:ℂ)*(r+1)+1 := by
  have rearr (j : Fin m) : (A j * A i * (A i * A j)).trace =
      (A j * A j * (A i * A i)).trace := by
    rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ (A j)]
    simp only [Matrix.mul_assoc]
  simp only [Matrix.mul_add,Matrix.trace_add,Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,
    smul_eq_mul,rearr,sum_add_distrib]
  rw [← Matrix.trace_sum,← Matrix.sum_mul,QUniform.size h ht]
  simp [Matrix.smul_mul,hg,ite_mul]
lemma energy (h : flat A c) (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0) (i : Fin m) :
    (∑ j, ∑ k, Complex.normSq (A k * (A i * A j)).trace) = r*c^2 + 3*c - 1 := by
  have step (j : Fin m) :
      (A j * A i * avg A (A i * A j)).trace +
        (∑ k, (Complex.normSq (A k * (A i * A j)).trace : ℂ)) =
      (c:ℂ)*(A j * A i * (A i * A j + (A i * A j).trace • 1)).trace := by
    rw [← test_part ha,conjTranspose_mul,(ha j).eq,(ha i).eq,← Matrix.trace_add,
        ← Matrix.mul_add,QUniform.channel h,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have eq := sum_congr (s₁ := univ) rfl fun j _ => step j
  rw [sum_add_distrib, sandwich h ht hg,← mul_sum,signal h ht hg] at eq
  apply Complex.ofReal_injective
  push_cast
  linear_combination eq
end FlatThird

theorem flat_observable_triple_energy {r m : ℕ} {c : ℝ}
    (A : Fin m → Matrix (Fin r) (Fin r) ℂ)
    (ha : ∀ i, (A i).IsHermitian) (ht : ∀ i, (A i).trace = 0)
    (hg : ∀ i j, (A i * A j).trace = if i = j then 1 else 0)
    (hf : ∀ x : Matrix (Fin r) Unit ℂ, ∑ i, ((xᴴ * A i * x) () ())^2 =
      (c:ℂ) * ((xᴴ * x) () ())^2) :
    (m:ℝ) = c * (r+1) * r ∧
    ∀ i, (∑ j, ∑ k, Complex.normSq (A k * (A i * A j)).trace) = r*c^2 + 3*c - 1 := by
  have h : QUniform.flat A c := by
    intro x
    simpa only [QUniform.f, Matrix.mul_one] using hf x
  exact ⟨QUniform.scale h ht hg,FlatThird.energy h ha ht hg⟩
