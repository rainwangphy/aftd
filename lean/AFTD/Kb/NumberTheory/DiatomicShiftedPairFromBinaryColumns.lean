import AFTD.Prelude
import AFTD.Kb.NumberTheory.DiatomicShiftedPairIntegralReduction
import AFTD.Kb.NumberTheory.BinaryLiftAdjugateCorner
import AFTD.Kb.NumberTheory.SymmetricDetModFourCharacteristic
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomicShiftOnePrecision
import AFTD.Kb.Tcs.SternShiftedHankelX
import AFTD.Kb.Tcs.SternShiftedHankelY
import AFTD.Kb.Tcs.SternShiftedHankel
import AFTD.Kb.Tcs.M

/-!
# diatomic_shifted_pair_from_binary_columns

Topic: elementary_number_theory   Node: 7312b67ba209

Provenance: helper lemma. Part of the moment reduction for stern_shifted_hankel_pair_base_distribution, OP-3911. The shift-one determinants are from arXiv:2612.26228, Section 5.1. Experiments 73251 and 73257.

Let n+2=4k, k positive, M the integral corrected shift-one matrix of order n+2, e the last unit vector and f the penultimate unit vector plus an integer multiple of e. Suppose c is characteristic for M modulo two, Mw=e and Mp=f modulo two, with eᵀw=fᵀw=eᵀp=cᵀe=0 and fᵀp=1 integrally. Set D=1−cᵀMc, U=2cᵀMw−wᵀMw, V=2−pᵀMp, W=wᵀMp. Then modulo four the normalized shifted Hankel pair is (D(UV−W²)/2, DU/2).
-/

namespace DiatomicEvaluation
open Matrix DiatomicPrecision
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ}

def coord (i : Fin n) : Fin n → ℤ := fun j => if j=i then 1 else 0
def last (n : ℕ) : Fin (n+2) := Fin.last (n+1)
def prev (n : ℕ) : Fin (n+2) := ⟨n,by omega⟩
def e (n : ℕ) := coord (last n)
def f (n : ℕ) (z : ℤ) := coord (prev n) + z • e n

lemma unit_pair (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    dotProduct (coord i) (M *ᵥ coord j) = M i j := by
  simp [dotProduct,coord,mulVec]

lemma symA (n : ℕ) : (A n).IsSymm := by
  ext i j
  simp only [transpose_apply,A,Nat.add_comm j.val i.val]
  ring

lemma higher (n : ℕ) :
    dotProduct (e n) ((A (n+2)).adjugate *ᵥ e n) = (A (n+1)).det := by
  rw [e,unit_pair,last,Matrix.adjugate_fin_succ_eq_det_submatrix,Fin.succAbove_last]
  rw [←two_mul,pow_mul,show (-1:ℤ)^2=1 by decide,one_pow,one_mul]
  rfl

lemma lower (n : ℕ) (h : (A (n+2)).det ≠ 0) (z : ℤ) :
    let M := A (n+2)
    let J := M.adjugate
    dotProduct (e n) (J *ᵥ e n) * dotProduct (f n z) (J *ᵥ f n z) -
      dotProduct (e n) (J *ᵥ f n z)^2 = M.det * (A n).det := by
  let M := A (n+2)
  let q : Fin 2 ⊕ Fin n ≃ Fin (n+2) := (Equiv.sumComm _ _).trans finSumFinEquiv
  have u : M.submatrix q q * M.adjugate.submatrix q q =
      M.det • (1 : Matrix (Fin 2 ⊕ Fin n) (Fin 2 ⊕ Fin n) ℤ) := by
    rw [submatrix_mul_equiv,mul_adjugate]
    ext i j; simp only [submatrix_apply,Matrix.smul_apply,one_apply,q.injective.eq_iff]
  have t := TwoColumns.cornerAux _ _ _ u
  have eq : (M.submatrix q q).toBlocks₂₂ = A n := by
    ext a b
    rfl
  rw [det_submatrix_equiv_self,det_fin_two,eq,sq,mul_assoc] at t
  have v := mul_left_cancel₀ h t
  have w : M.adjugate (prev n) (prev n)*M.adjugate (last n) (last n) -
      M.adjugate (prev n) (last n)*M.adjugate (last n) (prev n) = M.det*(A n).det := v
  have sym : M.adjugate (prev n) (last n) = M.adjugate (last n) (prev n) := by
    have hs : M.adjugate.IsSymm := by rw [Matrix.IsSymm,adjugate_transpose,show Mᵀ = M from symA _]
    exact hs.apply _ _
  dsimp only
  rw [←w]
  simp only [f,e,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,unit_pair]
  unfold M at sym ⊢
  rw [sym]
  ring

lemma replace_sign {x d D y : ℤ} (hx : (8:ℤ) ∣ x-d*y) (hd : (4:ℤ) ∣ d-D)
    (hy : (2:ℤ) ∣ y) : x/2 ≡ D*y/2 [ZMOD 4] := by
  have q : (8:ℤ) ∣ (d-D)*y := mul_dvd_mul hd hy
  rw [sub_mul] at q
  unfold Int.ModEq
  omega

end
end DiatomicEvaluation

open DiatomicEvaluation DiatomicPrecision Matrix in
theorem diatomic_shifted_pair_from_binary_columns (k n : ℕ) (hk : 1 ≤ k) (hn : n+2 = 4*k)
    (z : ℤ) (c w p r s : Fin (n+2) → ℤ)
    (hc : ∀ u : Fin (n+2) → ℤ, (2:ℤ) ∣ dotProduct u (A (n+2) *ᵥ u) -
      dotProduct c (A (n+2) *ᵥ u))
    (hr : A (n+2) *ᵥ w = e n + (2:ℤ) • r)
    (ht : A (n+2) *ᵥ p = f n z + (2:ℤ) • s)
    (h0 : dotProduct (e n) w = 0) (h1 : dotProduct (f n z) w = 0)
    (h2 : dotProduct (e n) p = 0) (h3 : dotProduct (f n z) p = 1)
    (h4 : dotProduct c (e n) = 0) :
    let M := A (n+2)
    let D := 1 - dotProduct c (M *ᵥ c)
    let U := 2 * dotProduct c (M *ᵥ w) - dotProduct w (M *ᵥ w)
    let V := 2 - dotProduct p (M *ᵥ p)
    let W := dotProduct w (M *ᵥ p)
    sternShiftedHankelX k ≡ D*(U*V-W^2)/2 [ZMOD 4] ∧
    sternShiftedHankelY k ≡ D*U/2 [ZMOD 4] := by
  let M := A (n+2)
  let d := M.det
  let D := 1-dotProduct c (M *ᵥ c)
  let U := 2 * dotProduct c (M *ᵥ w) - dotProduct w (M *ᵥ w)
  let V := 2 - dotProduct p (M *ᵥ p)
  let W := dotProduct w (M *ᵥ p)
  have ho : IsCoprime (A (n+2)).det 2 := by rw [hn]; exact DiatomicPrecision.coprime k hk
  have odd : ¬(2:ℤ) ∣ d := by
    intro hd
    obtain ⟨a,b,hb⟩ := ho
    change a*d+b*2=1 at hb
    obtain ⟨j,ej⟩ := hd
    rw [ej] at hb
    have : (2:ℤ) ∣ 1 := ⟨a*j+b,by linear_combination -hb⟩
    norm_num at this
  have hd : (4:ℤ) ∣ d-D := by
    have u := symmetric_det_mod_four_characteristic _ M (symA _) odd c hc
    change (4:ℤ) ∣ d-(1+((n+2:ℕ):ℤ)-dotProduct c (M *ᵥ c)) at u
    rw [show ((n+2:ℕ):ℤ)=4*(k:ℤ) by exact_mod_cast hn] at u
    unfold D
    omega
  have a := binary_lift_adjugate_corner M (symA _) ho c (e n) (f n z) w p r s hc hr ht h0
  dsimp only at a
  rw [dotProduct_sub,h4,sub_zero,h3,mul_one,h2,h1,zero_add,zero_sub,neg_sq] at a
  have ne : M.det ≠ 0 := by intro e; apply odd; rw [show d=0 from e]; simp
  have hx := a.2
  have hy := a.1
  rw [lower n ne z] at hx
  rw [higher] at hy
  have hx' : (8:ℤ) ∣ (A n).det - d*(U*V-W^2) := by
    have co : IsCoprime (8:ℤ) d := ho.symm.pow_left (m:=3)
    apply co.dvd_of_dvd_mul_left
    rw [mul_sub,←mul_assoc,←sq]
    exact hx
  have eu : (2:ℤ) ∣ U := by
    unfold U M
    rw [hr,dotProduct_add,dotProduct_add,dotProduct_comm w (e n),h0,
      dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    omega
  have ew : (2:ℤ) ∣ W := by
    unfold W M
    rw [ht,dotProduct_add,dotProduct_comm w (f n z),h1,dotProduct_smul,smul_eq_mul]
    omega
  have ex : (2:ℤ) ∣ U*V-W^2 :=
    dvd_sub (dvd_mul_of_dvd_left eu _) (by rw [sq];exact dvd_mul_of_dvd_left ew _)
  obtain ⟨x,y,_⟩ := diatomic_shifted_pair_integral_reduction k hk
  rw [show 4*k-2=n by omega] at x
  rw [show 4*k-1=n+1 by omega] at y
  dsimp only
  rw [x,y]
  exact ⟨replace_sign hx' hd ex, replace_sign hy hd eu⟩
