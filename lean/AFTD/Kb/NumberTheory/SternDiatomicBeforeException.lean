import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicEvenNorm
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation

/-!
# stern_diatomic_before_exception

Topic: elementary_number_theory   Node: ed926a2660d9

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. For every h=2^a, H(h,3h)²=4^(3h−2).
-/

namespace DiatomicNorm
open Matrix LUMoment

lemma downward {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (z : ℂ)
    (hl : ∀ i, A i (Fin.last n) = B i (Fin.last n))
    (hs : ∀ i (j : Fin n), A i j.castSucc = B i j.castSucc + z * A i j.succ) :
    A.det = B.det := by
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm A,
      ← Matrix.det_submatrix_equiv_self Fin.revPerm B]
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => z)
  · intro i
    change A i.rev (Fin.rev 0) = B i.rev (Fin.rev 0)
    rw [Fin.rev_zero,hl]
  · intro i j
    change A i.rev j.succ.rev = B i.rev j.succ.rev + z * A i.rev j.castSucc.rev
    rw [Fin.rev_succ, Fin.rev_castSucc, hs]

lemma pencil {m : ℕ} (hm : 0 < m) (f : ℕ → ℂ) (h : ℕ) (z : ℂ)
    (u : Fin m → ℂ)
    (hu : ∀ i : Fin m, (∑ j : Fin m, f (i.val+j.val+h) * u j) = f (i.val+m+h)) :
    ((hankel f h m) - z • (hankel f (h+1) m)).det =
      (hankel f h m).det * (1 + ∑ j : Fin m, -(z^(m-j.val)) * u j) := by
  cases m with
  | zero => omega
  | succ n =>
    let w : Fin (n+1) → ℂ := fun j => -(z^(n+1-j.val))
    let A := hankel f h (n+1)
    let C := A * (1 + replicateCol Unit u * replicateRow Unit w)
    have hc (i j : Fin (n+1)) : C i j =
        f (i.val+j.val+h) + f (i.val+(n+1)+h) * w j := by
      dsimp only [C,A]
      rw [Matrix.mul_add,Matrix.mul_one,Matrix.add_apply,← Matrix.mul_assoc,
        Matrix.mul_apply, Fintype.sum_unique]
      simp only [Matrix.mul_apply,replicateCol_apply,replicateRow_apply,hankel,hu]
    have he : C.det = (A - z • hankel f (h+1) (n+1)).det := by
      apply downward _ _ z
      · intro i
        rw [hc]
        simp only [w,A,hankel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Fin.val_last]
        rw [show i.val+(n+1)+h=i.val+n+(h+1) by omega,show n+1-n=1 by omega]
        ring
      · intro i j
        rw [hc,hc]
        simp only [w,A,hankel,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
          Fin.val_castSucc,Fin.val_succ]
        rw [show i.val+(j.val+1)+h=i.val+j.val+(h+1) by omega,
          show n+1-j.val=n+1-(j.val+1)+1 by omega,pow_succ]
        ring
    rw [← he]
    dsimp only [C]
    rw [det_mul,det_one_add_replicateCol_mul_replicateRow]
    rfl

end DiatomicNorm

namespace DiatomicNorm
open Matrix LUMoment

lemma rho_pow {z : ℂ} (hz : z^2 + z + 1 = 0) (a : ℕ) :
    (z^(2^a))^2 + z^(2^a) + 1 = 0 := by
  induction a with
  | zero => simpa using hz
  | succ a ih =>
    rw [pow_succ 2 a, pow_mul]
    linear_combination ((z^(2^a))^2 - z^(2^a) + 1)*ih

lemma special (a : ℕ) (z : ℂ) (hz : z^2 + z + 1 = 0) :
    let h := 2^a
    ((hankel S h (3*h)) - z • (hankel S (h+1) (3*h))).det =
      (hankel S h (3*h)).det * (2 * z^h) := by
  let h : ℕ := 2^a
  have hp : 0 < h := pow_pos (by decide) _
  let v : Fin (3*h) := ⟨0,by omega⟩
  let r : Fin (3*h) := ⟨h,by omega⟩
  let t : Fin (3*h) := ⟨2*h,by omega⟩
  let u : Fin (3*h) → ℂ := Pi.single v 2 + Pi.single r 1 - Pi.single t 1
  have eval (f : Fin (3*h) → ℂ) : ∑ j, f j * u j = f v * 2 + f r - f t := by
    change f ⬝ᵥ u = _
    simp [u,dotProduct_sub,dotProduct_add]
  have hu (i : Fin (3*h)) : ∑ j, S (i.val+j.val+h) * u j = S (i.val+3*h+h) := by
    rw [eval (fun j => S (i.val+j.val+h))]
    simp only [v,r,t, Nat.add_zero]
    rw [show i.val+h+h=i.val+2*h by omega, show i.val+2*h+h=i.val+3*h by omega,
      show i.val+3*h+h=i.val+4*h by omega]
    have he : S (i.val+4*h) + S (i.val+3*h) = 2 * S (i.val+h) + S (i.val+2*h) := by
      unfold S
      exact_mod_cast stern_diatomic_dyadic_relation a i.val (by omega)
    linear_combination -he
  dsimp only
  rw [pencil (m := 3*h) (by omega) S h z u hu, eval (fun j => -(z^(3*h-j.val)))]
  congr 1
  simp only [v,r,t,Nat.sub_zero]
  rw [show 3*h-h=2*h by omega,show 3*h-2*h=h by omega, pow_mul', pow_mul' z 2 h]
  have e : (z^h)^2 + z^h + 1 = 0 := rho_pow hz a
  linear_combination (1-2*z^h)*e

lemma double (a : ℕ) :
    let h := 2^a
    (hankel S (2*h) (3*(2*h))).det =
      (-1:ℂ)^(3*h) * 4 * (hankel S h (3*h)).det^2 := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (-3:ℂ) (n:=2) (by decide)
  let z := (w-1)/2
  have hz : z^2 + z + 1 = 0 := by
    dsimp [z]
    linear_combination hw / 4
  have hz' : (z^2)^2 + z^2 + 1 = 0 := by
    linear_combination (z^2-z+1)*hz
  let h : ℕ := 2^a
  have h3 : (z^2)^h*z^h = 1 := by
    rw [← mul_pow,show z^2*z=1 by linear_combination (z-1)*hz,one_pow]
  have hs := stern_diatomic_even_norm h (3*h) z hz
  dsimp only at hs
  have h₁ := special a z hz
  have h₂ := special a (z^2) hz'
  dsimp only at h₁ h₂
  change (hankel S (2*h) (3*(2*h))).det = (-1:ℂ)^(3*h) * 4 * (hankel S h (3*h)).det^2
  rw [show 3*(2*h)=2*(3*h) by omega,hs,h₁,h₂]
  change (-1:ℂ)^(3*h) * ((hankel S h (3*h)).det * (2 * (z^2)^h)) *
      ((hankel S h (3*h)).det * (2 * z^h)) = _
  linear_combination ((-1:ℂ)^(3*h) * 4 * (hankel S h (3*h)).det^2)*h3

lemma absval (a : ℕ) :
    let h := 2^a
    (hankel S h (3*h)).det^2 = (4:ℂ)^(3*h-2) := by
  induction a with
  | zero =>
    change (hankel S 1 3).det^2 = (4:ℂ)^1
    rw [Matrix.det_fin_three]
    obtain ⟨e0,e1,e2,e3,e4,e5,e6,e7,e8⟩ := DiatomicBlocks.small
    norm_num [hankel,S,e0,e1,e2,e3,e4,e5,e6,e7,e8]
  | succ a ih =>
    dsimp only at ih ⊢
    have hp : 0 < 2^a := pow_pos (by decide) _
    have he := double a
    dsimp only at he
    rw [pow_succ' 2 a,he,mul_pow,mul_pow,←pow_mul,show 3*2^a*2=2*(3*2^a) by omega,
      pow_mul,neg_sq, one_pow,one_pow,one_mul, ih, ← pow_mul,←pow_add]
    congr 1
    omega
end DiatomicNorm

theorem stern_diatomic_before_exception (a : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3*2^a)).det^2 = (4:ℚ)^(3*2^a-2) := by
  apply (Rat.castHom ℂ).injective
  rw [map_pow, RingHom.map_det,map_pow,map_ofNat]
  have he : (Rat.castHom ℂ).mapMatrix
      (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2^a) (3*2^a)) =
      LUMoment.hankel DiatomicNorm.S (2^a) (3*2^a) := by
    ext i j
    simp [LUMoment.hankel,DiatomicNorm.S]
  rw [he]
  exact DiatomicNorm.absval a
