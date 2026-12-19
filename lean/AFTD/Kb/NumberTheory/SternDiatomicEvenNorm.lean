import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_even_norm

Topic: elementary_number_theory   Node: 5357dfcd9616

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let z be a complex root of z²+z+1. If A and B are the order-m complex Hankel matrices of the diatomic sequence at shifts h and h+1, the order-2m determinant at shift 2h equals (−1)^m det(A−z²B) det(A−zB).
-/

namespace DiatomicNorm
open Matrix LUMoment

lemma block {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (z : ℂ) (hz : z^2 + z + 1 = 0) :
    (fromBlocks A (A+B) (A+B) B).det =
      (-1:ℂ)^m * (A-z^2 • B).det * (A-z • B).det := by
  let I : Matrix (Fin m) (Fin m) ℂ := 1
  let E := fromBlocks I 0 (z • I) I
  have hd : E.det = 1 := by simp [E,I]
  have e1 : (1+z) = -z^2 := by linear_combination hz
  have e2 : z^3 = 1 := by linear_combination (z-1)*hz
  have e3 : z^4 = z := by linear_combination z*e2
  have hp : E * fromBlocks A (A+B) (A+B) B * E =
      fromBlocks ((-z^2) • (A-z^2 • B)) (A+B) 0 (z • (A-z • B)) := by
    simp only [E,I,fromBlocks_multiply, Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,
      Matrix.mul_one,Matrix.smul_mul, Matrix.mul_smul, add_zero,zero_add]
    congr 1
    · ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply, smul_eq_mul]
      linear_combination (A i j)*hz - (B i j)*e3
    · ext i j
      simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
      linear_combination (A i j+B i j)*hz
    · ext i j
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
      linear_combination (B i j)*hz
  have hh := congrArg Matrix.det hp
  rw [det_mul,det_mul,hd,one_mul,mul_one,det_fromBlocks_zero₂₁,det_smul,det_smul,
    Fintype.card_fin] at hh
  rw [hh]
  have ez : (-z^2)^m*z^m=(-1:ℂ)^m := by
    rw [← mul_pow, show -z^2*z=-1 by linear_combination -e2]
  rw [← ez]
  ring

abbrev S (i : ℕ) : ℂ := sternDiatomic i

lemma split_blocks (h m : ℕ) :
    let e := DiatomicBlocks.perm m
    let A := hankel S h m
    let B := hankel S (h+1) m
    (hankel S (2*h) (2*m)).submatrix e e = fromBlocks A (A+B) (A+B) B := by
  dsimp only
  have even (k : ℕ) : S (2*k) = S k := congrArg Nat.cast (stern_diatomic_double_pair k).1
  have odd (k : ℕ) : S (2*k+1) = S k + S (k+1) := by
    unfold S
    rw [(stern_diatomic_double_pair k).2,Nat.cast_add]
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change S (2*i.val+2*j.val+2*h) = S (i.val+j.val+h)
      rw [show 2*i.val+2*j.val+2*h=2*(i.val+j.val+h) by omega,even]
    | inr j =>
      change S (2*i.val+(2*j.val+1)+2*h) = S (i.val+j.val+h) + S (i.val+j.val+(h+1))
      rw [show 2*i.val+(2*j.val+1)+2*h=2*(i.val+j.val+h)+1 by omega,odd,Nat.add_assoc _ h 1]
  | inr i =>
    cases j with
    | inl j =>
      change S (2*i.val+1+2*j.val+2*h) = S (i.val+j.val+h) + S (i.val+j.val+(h+1))
      rw [show 2*i.val+1+2*j.val+2*h=2*(i.val+j.val+h)+1 by omega,odd,Nat.add_assoc _ h 1]
    | inr j =>
      change S (2*i.val+1+(2*j.val+1)+2*h) = S (i.val+j.val+(h+1))
      rw [show 2*i.val+1+(2*j.val+1)+2*h=2*(i.val+j.val+(h+1)) by omega,even]

end DiatomicNorm

theorem stern_diatomic_even_norm (h m : ℕ) (z : ℂ) (hz : z^2 + z + 1 = 0) :
    let A := LUMoment.hankel (fun j => (sternDiatomic j : ℂ)) h m
    let B := LUMoment.hankel (fun j => (sternDiatomic j : ℂ)) (h+1) m
    (LUMoment.hankel (fun j => (sternDiatomic j : ℂ)) (2*h) (2*m)).det =
      (-1:ℂ)^m * (A-z^2 • B).det * (A-z • B).det := by
  have he := DiatomicNorm.split_blocks h m
  dsimp only at he
  have hd := congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self,DiatomicNorm.block _ _ z hz] at hd
  exact hd
