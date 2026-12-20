import AFTD.Prelude
import AFTD.Kb.Tcs.QubitDiagonalReadoutOfCutBound
import AFTD.Kb.Tcs.Code

/-!
# qubit_povm_skew_support

Topic: quantum   Node: 464b704432b8

Provenance: helper lemma. Step toward the lower bound in OP-4063, proposed here after arXiv:2612.14414.

For a family of n positive semidefinite complex n by n matrices and an arbitrary complex n by 2 matrix Q there is a skew-symmetric complex matrix S whose real bilinear value on the columns of Q equals the sum of square roots of the real parts of the compressed determinants. Its value on every other pair of columns is bounded above by the corresponding sum.
-/

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexInnerProductSpace ComplexOrder MatrixOrder
open Matrix Finset ReadCut Filter Topology
namespace ReadAround
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
variable {n : ℕ}

abbrev Ops (n : ℕ) := Fin n → Mat n
abbrev W (n : ℕ) := Fin n → ℂ

lemma viaMatrix (S : Mat n) (R : ReadCut.Code n) :
    form S R = ((Rᵀ * S * R) 0 1).re := by
  rw [Matrix.mul_assoc]
  simp only [form,Matrix.mul_apply,transpose_apply,Finset.mul_sum,Complex.re_sum,
    mul_left_comm]

lemma pull (S B : Mat n) (R : ReadCut.Code n) :
    form (Bᵀ * S * B) R = form S (B * R) := by
  simp only [viaMatrix,transpose_mul,Matrix.mul_assoc]

lemma wedge (B : Mat n) (R : ReadCut.Code n) :
    D (fun _ => 1) (B * R) = (Rᴴ * (Bᴴ * B) * R).det.re := by
  simp [D,diagonal_one,Matrix.mul_assoc]

lemma formSum (S : Ops n) (R : ReadCut.Code n) : form (∑ i, S i) R = ∑ i, form (S i) R := by
  simp only [viaMatrix,Matrix.mul_sum,Matrix.sum_mul,Matrix.sum_apply,Complex.re_sum]

end
end ReadAround
open ReadAround

theorem qubit_povm_skew_support {n : ℕ} (E : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hE : ∀ i, (E i).PosSemidef) (Q : Matrix (Fin n) (Fin 2) ℂ) :
    ∃ S : Matrix (Fin n) (Fin n) ℂ, S.transpose = -S ∧
      ReadCut.form S Q = ∑ i, Real.sqrt (Q.conjTranspose * E i * Q).det.re ∧
      ∀ R : Matrix (Fin n) (Fin 2) ℂ,
        ReadCut.form S R ≤ ∑ i, Real.sqrt (R.conjTranspose * E i * R).det.re := by
  choose B hB using fun i => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hE i).nonneg
  simp only [Matrix.star_eq_conjTranspose] at hB
  let T (i : Fin n) := (B i)ᵀ * part (fun _ => 1) (B i * Q) * B i
  have t (i : Fin n) : (T i)ᵀ = -T i := by
    simp only [T,transpose_mul,part_skew,transpose_transpose,Matrix.mul_assoc,
      Matrix.neg_mul,Matrix.mul_neg]
  refine ⟨∑ i, T i, by simp only [Matrix.transpose_sum,t,Finset.sum_neg_distrib],?_,?_⟩
  · rw [formSum]
    exact sum_congr rfl fun i _ => by rw [hB i,← wedge,← exact_part]; exact pull _ _ _
  · intro R
    rw [formSum]
    refine sum_le_sum fun i _ => ?_
    rw [hB i,← wedge]
    exact (pull _ _ _).trans_le (cs (fun _ => zero_le_one) _ _)
