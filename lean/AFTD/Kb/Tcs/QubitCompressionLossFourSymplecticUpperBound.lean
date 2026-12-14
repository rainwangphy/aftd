import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossDiagonalFamilyGe

/-!
# qubit_compression_loss_four_symplectic_upper_bound

Topic: quantum   Node: 5a034cea1606

Provenance: helper lemma. Four-dimensional reduction for OP-3544 (arXiv:2612.14414 Eq. (3)) using the five quaternionic bases in arXiv:2612.01010 and the fusion frame principle in arXiv:2101.11756. Experiment 60629.

For any finite family A of complex 4 by 4 matrices indexed by a finite type, let J be block diagonal with two identical blocks [[0,1],[-1,0]]. Some complex 4 by 2 matrix Q with Qᴴ Q = I satisfies ten times qubit_compression_loss A Q at most three times the sum over the family of the squared Frobenius norms of (A i − J (A i)ᵀ Jᴴ)/2. The transpose on A i is ordinary. No Hermiticity is assumed.
-/

namespace QTen
open Matrix Complex Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
def J : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]
def raw : Fin 10 → Matrix (Fin 4) (Fin 2) ℂ :=
  ![!![1,0; 0,1; 0,0; 0,0],
    !![0,0; 0,0; 1,0; 0,1],
    !![1,0; 0,1; 1,0; 0,1],
    !![1,0; 0,1; -1,0; 0,-1],
    !![1,0; 0,1; I,0; 0,-I],
    !![1,0; 0,1; -I,0; 0,I],
    !![1,0; 0,1; 0,1; -1,0],
    !![1,0; 0,1; 0,-1; 1,0],
    !![1,0; 0,1; 0,I; I,0],
    !![1,0; 0,1; 0,-I; -I,0]]
def d : Fin 10 → ℝ := ![1,1,1/2,1/2,1/2,1/2,1/2,1/2,1/2,1/2]
def Q (k : Fin 10) := ((Real.sqrt (d k):ℝ):ℂ) • raw k
lemma pos (k : Fin 10) : 0 ≤ d k := by fin_cases k <;> norm_num [d]
lemma pair (k : Fin 10) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    (Q k)ᴴ * X * Q k = (d k:ℂ) • ((raw k)ᴴ * X * raw k) := by
  unfold Q
  rw [conjTranspose_smul,← starRingEnd_apply,conj_ofReal,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,← ofReal_mul,Real.mul_self_sqrt (pos k)]

lemma vc42 (a : ℂ) (b : Fin 3 → ℂ) : vecCons a b (2 : Fin 4) = b 1 := rfl
lemma vc32 (a : ℂ) (b : Fin 2 → ℂ) : vecCons a b (2 : Fin 3) = b 1 := rfl
lemma frame (k : Fin 10) : (Q k)ᴴ * Q k = 1 := by
  have e := pair k 1
  rw [Matrix.mul_one,Matrix.mul_one] at e
  rw [e]
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      smul_eq_mul, ← starRingEnd_apply, Fin.sum_univ_succ, Finset.univ_eq_empty,
      Finset.sum_empty, add_zero] <;>
    norm_num [d, raw, Matrix.one_apply, Complex.I_mul_I, vc42, vc32]
def L (X : Matrix (Fin 2) (Fin 2) ℂ) :=
  normSq (X 0 0 - X 1 1) / 2 + normSq (X 0 1) + normSq (X 1 0)
def cost (k : Fin 10) (X : Matrix (Fin 4) (Fin 4) ℂ) :=
  d k * d k * L ((raw k)ᴴ * X * raw k)
def energy (X : Matrix (Fin 4) (Fin 4) ℂ) :=
  ∑ a, ∑ b, normSq (((1/2:ℂ) • (X - J * Xᵀ * Jᴴ)) a b)
lemma cost_eq (k : Fin 10) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    L ((Q k)ᴴ * X * Q k) = cost k X := by
  rw [pair]
  simp only [L,cost,Matrix.smul_apply,smul_eq_mul,← mul_sub,normSq_mul,normSq_ofReal]
  ring

lemma sum_cost (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ k, cost k X = 3 * energy X := by
  simp only [cost, L, energy, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply, ← starRingEnd_apply,
    Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  norm_num [raw, d, J]
  simp [Complex.normSq_apply,Complex.div_ofNat_re,Complex.div_ofNat_im]
  <;> ring

lemma pick {ι : Type} [Fintype ι] (A : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    ∃ P : Matrix (Fin 4) (Fin 2) ℂ, Pᴴ * P = 1 ∧
      10 * qubit_compression_loss A P ≤ 3 * ∑ i, energy (A i) := by
  have eq : ∑ k, qubit_compression_loss A (Q k) = 3 * ∑ i, energy (A i) := by
    have v : ∀ k, qubit_compression_loss A (Q k) = ∑ i, cost k (A i) := by
      intro k
      simp only [qubit_compression_loss,in1920_tl_normsq]
      exact sum_congr rfl fun i _ => cost_eq k (A i)
    simp_rw [v]
    rw [sum_comm]
    simp only [sum_cost,← mul_sum]
  by_contra! h
  have q := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty (fun k _ => h _ (frame k))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,eq] at q
  norm_num at q
end
end QTen

theorem qubit_compression_loss_four_symplectic_upper_bound {ι : Type} [Fintype ι]
    (A : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    let J : Matrix (Fin 4) (Fin 4) ℂ := !![0,1,0,0; -1,0,0,0; 0,0,0,1; 0,0,-1,0]
    ∃ Q : Matrix (Fin 4) (Fin 2) ℂ, Q.conjTranspose * Q = 1 ∧
      10 * qubit_compression_loss A Q ≤ 3 * ∑ i, ∑ a, ∑ b,
        Complex.normSq (((1/2:ℂ) • (A i - J * (A i).transpose * J.conjTranspose)) a b) := by
  exact QTen.pick A
