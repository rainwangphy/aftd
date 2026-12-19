import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_odd_order_factor

Topic: elementary_number_theory   Node: 5966e6446e66

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. Let T use the filtered entries s(j)+s(j+1)+s(j+2) in place of s(j). For all natural h and m, H(2h,2m+1) equals (−1)^m H(h,m+1) T(h,m).
-/

namespace DiatomicBlocks
open Matrix LUMoment

abbrev s (i : ℕ) : ℚ := sternDiatomic i
abbrev t (i : ℕ) : ℚ := s i + s (i+1) + s (i+2)

lemma even (k : ℕ) : s (2*k) = s k := by
  exact congrArg Nat.cast (stern_diatomic_double_pair k).1

lemma odd (k : ℕ) : s (2*k+1) = s k + s (k+1) := by
  unfold s
  rw [(stern_diatomic_double_pair k).2, Nat.cast_add]

noncomputable def split (p q n : ℕ) (h : p+q=n) (h₁ : q ≤ p) (h₂ : p ≤ q+1) :
    Fin p ⊕ Fin q ≃ Fin n :=
  Equiv.ofBijective (Sum.elim (fun i => ⟨2*i.val,by omega⟩)
    (fun i => ⟨2*i.val+1,by omega⟩)) (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [h]⟩
      intro i j h
      cases i <;> cases j <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.mk.injEq] at h
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega)))

def D (m : ℕ) : Matrix (Fin (m+1)) (Fin m) ℚ := fun i j =>
  (if i=j.castSucc then 1 else 0) + (if i=j.succ then 1 else 0)

lemma step {k m : ℕ} (A : Matrix (Fin k) (Fin (m+1)) ℚ) (i : Fin k) (j : Fin m) :
    (A * D m) i j = A i j.castSucc + A i j.succ := by
  simp [Matrix.mul_apply, D, mul_add, Finset.sum_add_distrib]

def C (h m : ℕ) : Matrix (Fin m) (Fin (m+1)) ℚ :=
  fun i j => s (i.val+j.val+h) + s (i.val+j.val+h+1)

lemma oddBlocks (h m : ℕ) :
    let e := split (m+1) m (2*m+1) (by omega) (by omega) (by omega)
    let A := hankel s h (m+1)
    (hankel s (2*h) (2*m+1)).submatrix e e =
      fromBlocks A (A * D m) (C h m) (hankel s (h+1) m) := by
  dsimp only
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change s (2*i.val+2*j.val+2*h) = s (i.val+j.val+h)
      rw [show 2*i.val+2*j.val+2*h = 2*(i.val+j.val+h) by omega,even]
    | inr j =>
      change s (2*i.val+(2*j.val+1)+2*h) = (hankel s h (m+1)*D m) i j
      rw [step, show 2*i.val+(2*j.val+1)+2*h = 2*(i.val+j.val+h)+1 by omega,odd]
      simp only [hankel, Fin.val_castSucc, Fin.val_succ]
      rw [show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega]
  | inr i =>
    cases j with
    | inl j =>
      change s (2*i.val+1+2*j.val+2*h) = s (i.val+j.val+h)+s (i.val+j.val+h+1)
      rw [show 2*i.val+1+2*j.val+2*h=2*(i.val+j.val+h)+1 by omega,odd]
    | inr j =>
      change s (2*i.val+1+(2*j.val+1)+2*h) = s (i.val+j.val+(h+1))
      rw [show 2*i.val+1+(2*j.val+1)+2*h=2*(i.val+j.val+(h+1)) by omega,even]

lemma triangular {p m : ℕ} (A : Matrix (Fin p) (Fin p) ℚ) (B : Matrix (Fin m) (Fin m) ℚ)
    (E : Matrix (Fin m) (Fin p) ℚ) (F : Matrix (Fin p) (Fin m) ℚ) :
    (fromBlocks A (A * F) E B).det = A.det * (B - E * F).det := by
  have h : fromBlocks A (A * F) E B =
      fromBlocks A 0 E (B-E*F) * fromBlocks (1 : Matrix (Fin p) (Fin p) ℚ) F 0 1 := by
    rw [fromBlocks_multiply]
    simp
  rw [h, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, det_one, one_mul, mul_one]

lemma difference (h m : ℕ) : hankel s (h+1) m - C h m * D m = -hankel t h m := by
  ext i j
  rw [Matrix.sub_apply,step]
  simp only [hankel,C,Matrix.neg_apply,Fin.val_castSucc, Fin.val_succ,t]
  rw [show i.val+(j.val+1)+h=i.val+j.val+h+1 by omega,
    show i.val+j.val+(h+1)=i.val+j.val+h+1 by omega]
  ring

end DiatomicBlocks

theorem stern_diatomic_odd_order_factor (h m : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2*h) (2*m+1)).det =
      (-1:ℚ)^m * (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) h (m+1)).det *
        (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
          sternDiatomic (j+2)) h m).det := by
  open DiatomicBlocks Matrix LUMoment in
    have hb := oddBlocks h m
    dsimp only at hb
    have he := congrArg Matrix.det hb
    rw [Matrix.det_submatrix_equiv_self, triangular, difference, Matrix.det_neg, Fintype.card_fin] at he
    change (hankel s (2*h) (2*m+1)).det = (-1:ℚ)^m * (hankel s h (m+1)).det * (hankel t h m).det
    rw [he]
    ring
