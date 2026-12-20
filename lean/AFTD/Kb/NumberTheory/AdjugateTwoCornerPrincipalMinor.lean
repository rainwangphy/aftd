import AFTD.Prelude
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# adjugate_two_corner_principal_minor

Topic: elementary_number_theory   Node: ff8aef7fab9c

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Reduction of the redoubling congruence to two approximate inverse columns and the characteristic vector.

For an integer matrix of order n+2 with nonzero determinant, the leading two by two principal minor of its adjugate equals its determinant times the trailing n by n principal minor of the original matrix.
-/

namespace TwoColumns
open Matrix
variable {n : ℕ}

lemma cornerAux (P Q : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ) (d : ℤ)
    (h : P*Q=d • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ)) :
    P.det*Q.toBlocks₁₁.det=d^2*P.toBlocks₂₂.det := by
  let M := fromBlocks Q.toBlocks₁₁ (0 : Matrix (Fin 2) (Fin n) ℤ) Q.toBlocks₂₁
    (1 : Matrix (Fin n) (Fin n) ℤ)
  have e : P*M=fromBlocks (d • (1 : Matrix (Fin 2) (Fin 2) ℤ)) P.toBlocks₁₂ 0 P.toBlocks₂₂ := by
    have f := congrArg Matrix.toBlocks₁₁ h
    have g := congrArg Matrix.toBlocks₂₁ h
    rw [←fromBlocks_toBlocks P,←fromBlocks_toBlocks Q,fromBlocks_multiply,toBlocks_fromBlocks₁₁] at f
    rw [←fromBlocks_toBlocks P,←fromBlocks_toBlocks Q,fromBlocks_multiply,toBlocks_fromBlocks₂₁] at g
    have a : (d • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ)).toBlocks₁₁ = d • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by ext i j;simp [toBlocks₁₁,one_apply]
    have b : (d • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ)).toBlocks₂₁ = 0 := by ext i j;simp [toBlocks₂₁,one_apply]
    rw [a] at f
    rw [b] at g
    unfold M
    conv_lhs => lhs;rw [←fromBlocks_toBlocks P]
    rw [fromBlocks_multiply,f,g];simp only [Matrix.mul_zero,Matrix.mul_one,zero_add]
  have he:=congrArg Matrix.det e
  unfold M at he
  rw [det_mul,det_fromBlocks_zero₂₁,det_smul,det_one,Fintype.card_fin,mul_one,
    det_fromBlocks_zero₁₂,det_one,mul_one] at he
  exact he
end TwoColumns

open Matrix

theorem adjugate_two_corner_principal_minor (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℤ)
    (h : M.det ≠ 0) :
    let i : Fin (n+2) := ⟨0,by omega⟩
    let j : Fin (n+2) := ⟨1,by omega⟩
    M.adjugate i i * M.adjugate j j - M.adjugate i j * M.adjugate j i =
      M.det * (M.submatrix (fun a : Fin n => a.succ.succ) (fun a : Fin n => a.succ.succ)).det := by
  let e : Fin 2 ⊕ Fin n ≃ Fin (n+2) := finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))
  have u : M.submatrix e e * M.adjugate.submatrix e e =
      M.det • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ) := by
    rw [submatrix_mul_equiv,mul_adjugate]
    ext i j; simp only [submatrix_apply,Matrix.smul_apply,one_apply,e.injective.eq_iff]
  have t:=TwoColumns.cornerAux _ _ _ u
  have eq : (M.submatrix e e).toBlocks₂₂=M.submatrix
      (fun a : Fin n => a.succ.succ) (fun a : Fin n => a.succ.succ) := by
    have r (a : Fin n) : e (.inr a)=a.succ.succ := by
      apply Fin.ext
      change 2+a.val=a.val+1+1
      omega
    ext a b
    change M (e (.inr a)) (e (.inr b))=_
    rw [r,r];rfl
  rw [det_submatrix_equiv_self,det_fin_two,eq,sq,mul_assoc] at t
  exact mul_left_cancel₀ h t
