import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_even_descent

Topic: elementary_number_theory   Node: 3465c1c545be

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). An intermediate step for the dyadic shift problem.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. Write T(h,n) for the analogous determinant with entries s(i+j+h)+s(i+j+h+1)+s(i+j+h+2). If H(2h+2,2m) vanishes then either T(h,m) vanishes or both H(h+1,m) and H(h+1,m+1) vanish.
-/

namespace DiatomicBlocks
open Matrix LUMoment

lemma sentinel {h n : ℕ} (ha : spare (hankel s (h+1) n)) :
    ∃ v : Fin n → ℚ, v ≠ 0 ∧ ∀ i ≤ n, row h v i = 0 := by
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => row h v 0
      map_add' := by intros; simp [row,mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [row,Finset.mul_sum,mul_left_comm] }
  obtain ⟨v,hv,hk,hf⟩ := ha f
  refine ⟨v,hv,?_⟩
  rintro (_|i) hi
  · exact hf
  · have eq (j : Fin n) : i+1+j.val+h=i+j.val+(h+1) := by omega
    simp only [row,eq]
    exact congrFun hk ⟨i,by omega⟩

lemma twozeros {h m : ℕ} (v : Fin m → ℚ) (hv : v ≠ 0) (hz : ∀ i ≤ m, row h v i = 0) :
    (hankel s h m).det = 0 ∧ (hankel s h (m+1)).det = 0 := by
  constructor
  · exact Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨v,hv,funext fun i => hz i.val (Nat.le_of_lt i.isLt)⟩
  · apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨Fin.snoc v (0:ℚ),?_,?_⟩
    · intro he
      apply hv
      funext i
      simpa using congrFun he i.castSucc
    · funext i
      simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_castSucc,
        Fin.snoc_last,Fin.snoc_castSucc, mul_zero,add_zero,hankel,Fin.val_castSucc]
      exact hz i.val (by omega)

lemma at_even (h i : ℕ) {m : ℕ} (v : Fin (2*m) → ℚ) :
    row (2*h+1) v (2*i) =
      row h (left v) i + row (h+1) (left v) i + row (h+1) (right v) i := by
  rw [row,parts]
  unfold row
  conv_rhs => lhs; rw [← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change s (2*i+2*j.val+(2*h+1)) * left v j = _
    rw [show 2*i+2*j.val+(2*h+1)=2*(i+j.val+h)+1 by omega,odd,add_mul,
      show i+j.val+h+1=i+j.val+(h+1) by omega]
  · apply Finset.sum_congr rfl
    intro j _
    change s (2*i+(2*j.val+1)+(2*h+1)) * right v j = _
    rw [show 2*i+(2*j.val+1)+(2*h+1)=2*(i+j.val+(h+1)) by omega,even]

lemma at_odd (h i : ℕ) {m : ℕ} (v : Fin (2*m) → ℚ) :
    row (2*h+1) v (2*i+1) =
      row (h+1) (left v) i + (row (h+1) (right v) i + row (h+1) (right v) (i+1)) := by
  rw [row,parts]
  unfold row
  conv_rhs => rhs; rw [← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    change s (2*i+1+2*j.val+(2*h+1)) * left v j = _
    rw [show 2*i+1+2*j.val+(2*h+1)=2*(i+j.val+(h+1)) by omega,even]
  · apply Finset.sum_congr rfl
    intro j _
    change s (2*i+1+(2*j.val+1)+(2*h+1)) * right v j = _
    rw [show 2*i+1+(2*j.val+1)+(2*h+1)=2*(i+j.val+(h+1))+1 by omega,odd,add_mul,
      show i+j.val+(h+1)+1=i+1+j.val+(h+1) by omega]

lemma restrict_even (h m : ℕ) (hz : (hankel s (2*h+2) (2*m)).det = 0)
    (ht : (hankel t h m).det ≠ 0) :
    (hankel s (h+1) m).det = 0 ∧ (hankel s (h+1) (m+1)).det = 0 := by
  rw [show 2*h+2=2*(h+1) by omega] at hz
  have ha := extra hz
  rw [show 2*(h+1)=2*h+1+1 by omega] at ha
  obtain ⟨v,hv,he⟩ := sentinel ha
  have hl : left v = 0 := by
    by_contra hl
    apply ht
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨left v,hl,?_⟩
    funext i
    have e₁ := he (2*i.val) (by omega)
    have e₂ := he (2*(i.val+1)) (by omega)
    have e₃ := he (2*i.val+1) (by omega)
    rw [at_even] at e₁ e₂
    rw [at_odd] at e₃
    have heq : (hankel t h m *ᵥ left v) i =
        row h (left v) i.val + row h (left v) (i.val+1) + row (h+1) (left v) (i.val+1) := by
      simp only [Matrix.mulVec,dotProduct,hankel,t,add_mul,Finset.sum_add_distrib,row]
      have eq (j : Fin m) : i.val+j.val+h+1=i.val+1+j.val+h := by omega
      have eq' (j : Fin m) : i.val+j.val+h+2=i.val+1+j.val+(h+1) := by omega
      simp only [eq,eq']
    rw [heq,Pi.zero_apply]
    linarith
  apply twozeros (right v) (fun hr => hv (ext_zero hl hr))
  intro i hi
  have hr := he (2*i) (by omega)
  rw [at_even,hl] at hr
  simpa [row] using hr

end DiatomicBlocks

theorem stern_diatomic_even_descent (h m : ℕ)
    (hz : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2*h+2) (2*m)).det = 0) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) h m).det = 0 ∨
    ((LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (h+1) m).det = 0 ∧
     (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (h+1) (m+1)).det = 0) :=
  or_iff_not_imp_left.mpr (DiatomicBlocks.restrict_even h m hz)
