import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicBeforeException
import AFTD.Kb.NumberTheory.SternDiatomicDyadicBreak
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_after_exception

Topic: elementary_number_theory   Node: 0d9693df36bf

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. For every h=2^a, H(h,3h+2)=−16 H(h,3h).
-/

namespace DiatomicBorder
open Matrix LUMoment DiatomicBlocks

lemma schur {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (B : Matrix (Fin m) (Fin 2) ℚ)
    (D : Matrix (Fin 2) (Fin 2) ℚ) (u : Fin m → ℚ)
    (ha : A.det ≠ 0) (sa : Aᵀ = A) (sd : Dᵀ = D)
    (hu : A *ᵥ u = B.col 0)
    (h₀ : D 0 0 - (Bᵀ *ᵥ u) 0 = 0)
    (h₁ : D 1 0 - (Bᵀ *ᵥ u) 1 = -4) :
    (fromBlocks A B Bᵀ D).det = -16 * A.det := by
  let : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr ha)
  let S := D - Bᵀ * ⅟A * B
  have hs : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_sub,sd,Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.invOf_eq_nonsing_inv,
      Matrix.transpose_nonsing_inv,sa,Matrix.mul_assoc]
  have hv (i : Fin 2) : S i 0 = D i 0 - (Bᵀ *ᵥ u) i := by
    have he : (Bᵀ * ⅟A * B) *ᵥ Pi.single 0 1 = Bᵀ *ᵥ u := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_single_one, ← hu,
        Matrix.mulVec_mulVec,Matrix.mul_assoc,invOf_mul_self,Matrix.mul_one]
    rw [Matrix.mulVec_single_one] at he
    exact congrArg (fun x => D i 0 - x) (congrFun he i)
  have hz : S 0 1 = S 1 0 := by
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 0) hs
  rw [Matrix.det_fromBlocks₁₁]
  change A.det * S.det = _
  rw [Matrix.det_fin_two,hz,hv 0,hv 1,h₀,h₁]
  ring

lemma border (a : ℕ) :
    let h := 2^a
    let m := 3*h
    (hankel s h (m+2)).det = -16 * (hankel s h m).det := by
  let h : ℕ := 2^a
  let m := 3*h
  let A := hankel s h m
  let B : Matrix (Fin m) (Fin 2) ℚ := fun i j => s (i.val + (m+j.val) + h)
  let E := hankel s (2*m+h) 2
  have hb : (hankel s h (m+2)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks A B Bᵀ E := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => rfl
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change s (m+i.val+j.val+h)=s (j.val+(m+i.val)+h)
        rw [Nat.add_comm (m+i.val)]
      | inr j =>
        change s (m+i.val+(m+j.val)+h) = s (i.val+j.val+(2*m+h))
        congr 1
        omega
  have hd := congrArg Matrix.det hb
  rw [Matrix.det_submatrix_equiv_self] at hd
  have hA : A.det ≠ 0 := by
    intro hz
    have he : A.det^2 = (4:ℚ)^(m-2) := stern_diatomic_before_exception a
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at he
    exact (by positivity : 0 < (4:ℚ)^(m-2)).ne he
  have hp : 0 < h := pow_pos (by decide) _
  let z : Fin m := ⟨0,by dsimp [m]; omega⟩
  let r : Fin m := ⟨h,by dsimp [m]; omega⟩
  let t : Fin m := ⟨2*h,by dsimp [m]; omega⟩
  let u : Fin m → ℚ := Pi.single z 2 + Pi.single r 1 - Pi.single t 1
  have eval (i : ℕ) : (fun j : Fin m => s (i+j.val+h)) ⬝ᵥ u =
      s (i+h)*2 + s (i+2*h) - s (i+3*h) := by
    simp [u,z,r,t,dotProduct_sub,dotProduct_add, show i+h+h=i+2*h by omega,
      show i+2*h+h=i+3*h by omega]
  have he (i : ℕ) (hi : i ≤ m) : s (i+h)*2 + s (i+2*h) - s (i+3*h) = s (i+m+h) := by
    rw [show i+m+h=i+4*h by dsimp [m]; omega]
    have hrel : s (i+4*h)+s (i+3*h) = 2*s (i+h)+s (i+2*h) := by
      unfold s
      exact_mod_cast stern_diatomic_dyadic_relation a i hi
    linarith
  have hv (i : Fin 2) : (Bᵀ *ᵥ u) i =
      s (m+i.val+h)*2 + s (m+i.val+2*h) - s (m+i.val+3*h) := by
    rw [← eval]
    change (fun j : Fin m => s (j.val+(m+i.val)+h)) ⬝ᵥ u = _
    congr 1
    funext j
    rw [Nat.add_comm j.val]
  change (hankel s h (m+2)).det = _
  rw [hd]
  apply schur A B E u hA
  · ext i j
    change s (j.val+i.val+h)=s (i.val+j.val+h)
    rw [Nat.add_comm j.val]
  · ext i j
    change s (j.val+i.val+(2*m+h))=s (i.val+j.val+(2*m+h))
    rw [Nat.add_comm j.val]
  · funext i
    exact (eval i.val).trans (he i.val i.isLt.le)
  · rw [hv,he _ (by simp)]
    change s (0+0+(2*m+h)) - s (m+0+m+h) = 0
    rw [show 0+0+(2*m+h)=m+0+m+h by omega,sub_self]
  · rw [hv]
    change s (1+0+(2*m+h)) - (s (m+1+h)*2 + s (m+1+2*h) - s (m+1+3*h)) = -4
    rw [show 1+0+(2*m+h)=m+1+4*h by dsimp [m]; omega]
    have hk : s (m+1+4*h) + s (m+1+3*h) + 4 = 2*s (m+1+h)+s (m+1+2*h) := by
      unfold s
      have hx := stern_diatomic_dyadic_break a
      dsimp only at hx
      exact_mod_cast hx
    linarith

end DiatomicBorder

theorem stern_diatomic_after_exception (a : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3*2^a+2)).det =
      -16 * (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3*2^a)).det :=
  DiatomicBorder.border a
