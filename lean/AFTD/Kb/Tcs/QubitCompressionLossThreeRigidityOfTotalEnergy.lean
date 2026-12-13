import AFTD.Prelude
import AFTD.Kb.Tcs.QubitCompressionLoss
import AFTD.Kb.Tcs.QubitCompressionLossThreeLeTwoThirds
import AFTD.Kb.Tcs.TracelessThreeByThreeUnitarilyZeroDiagonal
import AFTD.Kb.Tcs.QubitCompressionLossUnitaryConj
import AFTD.Kb.Tcs.QubitCompressionLossHollowExtremumRowOrthogonality

/-!
# qubit_compression_loss_three_rigidity_of_total_energy

Topic: quantum   Node: 0d3a9b97976f

Provenance: original. Related work: OP-3544, motivated by arXiv:2612.14414, Equation (3) on rank-two scalar compression. The paper gives exact compression below the critical dimension. This concerns rigidity at the critical dimension in size three.

For two traceless Hermitian three by three complex matrices of total squared Frobenius norm two, if every orthonormal two-frame has compression loss at least two thirds, the matrices commute. No separate normalization or orthogonality assumption on the two matrices is required.
-/

namespace OP3544.Three
open Matrix Complex
open scoped ComplexConjugate
set_option maxHeartbeats 1500000

lemma det {x y u v r s : ℂ} (a : x*r+y*s=0) (b : u*r+v*s=0)
    (c : r*conj r+s*conj s=1/3) : x*v=y*u := by
  have e : (x*v-y*u)*r=0 := by linear_combination v*a-y*b
  have f : (x*v-y*u)*s=0 := by linear_combination x*b-u*a
  linear_combination 3*conj r*e+3*conj s*f-3*(x*v-y*u)*c

lemma same {x y u v : ℂ} (a : x*v=y*u)
    (b : x*conj x+y*conj y=1/3) (c : u*conj u+v*conj v=1/3) :
    x*conj y = u*conj v := by
  have e : conj x*conj v=conj y*conj u := by simpa using congrArg (starRingEnd ℂ) a
  linear_combination 3*conj y*conj v*a - 3*x*u*e - 3*x*conj y*c + 3*u*conj v*b

lemma hollow (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ j, (A j).IsHermitian) (hd : ∀ j i, A j i i = 0)
    (ht : ∑ j, (A j * A j).trace.re = 2)
    (hg : ∀ Q : Matrix (Fin 3) (Fin 2) ℂ, Qᴴ * Q = 1 → 2/3 ≤ qubit_compression_loss A Q) :
    A 0 * A 1 = A 1 * A 0 := by
  have key := qubit_compression_loss_hollow_extremum_row_orthogonality A (1/3) h hd
    (by rw [ht]; norm_num) (by intro Q u; simpa [div_eq_mul_inv] using hg Q u)
  have diag : ∀ a b : Fin 3, a ≠ b →
      A 0 a b * conj (A 0 a b) + A 1 a b * conj (A 1 a b) = 1/3 := by
    intro a b ne
    have e := key a b b ne.symm ne
    rw [Fin.sum_univ_two,← (h 0).apply b a,← (h 1).apply b a] at e
    simpa using e
  have u := diag 0 1 (by decide)
  have v := diag 1 2 (by decide)
  have w := diag 2 0 (by decide)
  have pair : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
      A 0 a b * A 0 b c + A 1 a b * A 1 b c = 0 := by
    intro a b c ab bc ac
    have e := key b c a bc.symm ab.symm
    rw [Fin.sum_univ_two, if_neg ac.symm] at e
    linear_combination e
  have uv := pair 0 1 2 (by decide) (by decide) (by decide)
  have vw := pair 1 2 0 (by decide) (by decide) (by decide)
  have wu := pair 2 0 1 (by decide) (by decide) (by decide)
  have p := det (x:=A 0 0 1) (y:=A 1 0 1) (by linear_combination wu) vw w
  have q := det (x:=A 0 1 2) (y:=A 1 1 2) (by linear_combination uv) wu u
  have r := det (x:=A 0 2 0) (y:=A 1 2 0) (by linear_combination vw) uv v
  have i := same p u v
  have j := same q v w
  have k := same r w u
  have cp := congrArg (starRingEnd ℂ) p
  have cq := congrArg (starRingEnd ℂ) q
  have cr := congrArg (starRingEnd ℂ) r
  have ci := congrArg (starRingEnd ℂ) i
  have cj := congrArg (starRingEnd ℂ) j
  have ck := congrArg (starRingEnd ℂ) k
  simp only [map_mul,starRingEnd_self_apply] at cp cq cr ci cj ck
  have rev : ∀ j a b, A j b a = conj (A j a b) := fun j a b => ((h j).apply b a).symm
  have o : (⟨1,by decide⟩ : Fin 3) = 1 := rfl
  have t : (⟨2,by decide⟩ : Fin 3) = 2 := rfl
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [o,t,Fin.zero_eta,Fin.isValue,Matrix.mul_apply,Fin.sum_univ_three,
      hd,rev 0 0 1,rev 1 0 1,rev 0 1 2,rev 1 1 2,rev 0 2 0,rev 1 2 0,
      zero_mul,mul_zero,add_zero,zero_add]
  · linear_combination ck - k
  · linear_combination -cq
  · linear_combination p
  · linear_combination q
  · linear_combination ci - i
  · linear_combination -cr
  · linear_combination -cp
  · linear_combination r
  · linear_combination cj - j

end OP3544.Three

theorem qubit_compression_loss_three_rigidity_of_total_energy
    (A : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (hH : ∀ j, (A j).IsHermitian)
    (htr : ∀ j, (A j).trace = 0)
    (ht : ∑ j, (A j * A j).trace.re = 2)
    (hg : ∀ Q : Matrix (Fin 3) (Fin 2) ℂ, Q.conjTranspose * Q = 1 → 2/3 ≤ qubit_compression_loss A Q) :
    A 0 * A 1 = A 1 * A 0 := by
  obtain ⟨U, hU, hd⟩ := traceless_three_by_three_unitarily_zero_diagonal (A 0 + Complex.I • A 1) (by simp [htr])
  have hreal : ∀ j a, ((U.conjTranspose * A j * U) a a).im = 0 := by
    intro j a
    have hB : (U.conjTranspose * A j * U).IsHermitian := by
      have := hH j
      unfold Matrix.IsHermitian at this ⊢
      simp [Matrix.conjTranspose_mul, this, Matrix.mul_assoc]
    have h := hB.apply a a
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  have hsplit : ∀ a, (U.conjTranspose * A 0 * U) a a + Complex.I * (U.conjTranspose * A 1 * U) a a = 0 := by
    intro a
    have := hd a
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul] using this
  have hzero : ∀ j a, (U.conjTranspose * A j * U) a a = 0 := by
    intro j a
    have hre := congrArg Complex.re (hsplit a)
    have him := congrArg Complex.im (hsplit a)
    simp [hreal] at hre him
    fin_cases j
    · exact Complex.ext hre (hreal 0 a)
    · exact Complex.ext him (hreal 1 a)
  have hU' : U * U.conjTranspose = 1 := mul_eq_one_comm.mp hU
  let B := fun j => U.conjTranspose * A j * U
  have mult : ∀ i j, B i * B j = U.conjTranspose * (A i * A j) * U := by
    intro i j
    calc
      _ = U.conjTranspose * A i * (U * U.conjTranspose) * A j * U := by
        simp only [B,Matrix.mul_assoc]
      _ = _ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hb : ∀ j, (B j).IsHermitian := by
    intro j
    unfold B Matrix.IsHermitian
    simp [Matrix.conjTranspose_mul,(hH j).eq,Matrix.mul_assoc]
  have bt : ∑ j, (B j * B j).trace.re = 2 := by
    rw [← ht]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mult, Matrix.trace_mul_cycle, hU',Matrix.one_mul]
  have bg : ∀ Q : Matrix (Fin 3) (Fin 2) ℂ, Q.conjTranspose * Q = 1 →
      2/3 ≤ qubit_compression_loss B Q := by
    intro Q q
    unfold B
    rw [qubit_compression_loss_unitary_conj]
    apply hg
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ U,hU,Matrix.one_mul,q]
  have e := OP3544.Three.hollow B hb hzero bt bg
  rw [mult,mult] at e
  have restore : ∀ M : Matrix (Fin 3) (Fin 3) ℂ,
      U * (U.conjTranspose * M * U) * U.conjTranspose = M := by
    intro M
    rw [← Matrix.mul_assoc U,← Matrix.mul_assoc U,hU',Matrix.one_mul,Matrix.mul_assoc,hU',Matrix.mul_one]
  exact (restore _).symm.trans ((congrArg (fun T => U * T * U.conjTranspose) e).trans (restore _))
