import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair

/-!
# stern_diatomic_even_neighbors

Topic: elementary_number_theory   Node: c64cf2ce0f51

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). Auxiliary result for the dyadic vanishing criterion.

Let H(h,n) be the order-n rational Hankel determinant with entries s(h+i+j) starting at i=j=0, where s is the diatomic sequence. For every h,m, if H(2h,2m) vanishes, both H(2h,2m−1) and H(2h,2m+1) vanish.
-/

namespace DiatomicBlocks
open Matrix LUMoment

noncomputable def perm (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2*m) :=
  split m m (2*m) (by omega) le_rfl (by omega)

def row {m : ℕ} (h : ℕ) (v : Fin m → ℚ) (i : ℕ) :=
  ∑ j : Fin m, s (i + j.val + h) * v j

noncomputable def left {m : ℕ} (v : Fin (2*m) → ℚ) (i : Fin m) := v (perm m (.inl i))
noncomputable def right {m : ℕ} (v : Fin (2*m) → ℚ) (i : Fin m) := v (perm m (.inr i))

lemma ext_zero {m : ℕ} {v : Fin (2*m) → ℚ} (hl : left v = 0) (hr : right v = 0) :
    v = 0 := by
  funext i
  obtain ⟨j,rfl⟩ := (perm m).surjective i
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j

lemma parts {m : ℕ} (f : Fin (2*m) → ℚ) :
    ∑ i, f i = (∑ i : Fin m, f (perm m (.inl i))) + ∑ i : Fin m, f (perm m (.inr i)) := by
  rw [← (perm m).sum_comp f, Fintype.sum_sum_type]

lemma kernel {h m : ℕ} {v : Fin (2*m) → ℚ} :
    hankel s (2*h) (2*m) *ᵥ v = 0 ↔
      ∀ i < m, row h (left v) (i+1) = row h (right v) i ∧
        row h (left v) i + row h (right v) i + row h (right v) (i+1) = 0 := by
  have ha (i : Fin m) :
      (hankel s (2*h) (2*m) *ᵥ v) (perm m (.inl i)) =
        row h (left v) i + row h (right v) i + row h (right v) (i.val+1) := by
    rw [Matrix.mulVec, dotProduct, parts]
    unfold row
    rw [add_assoc]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      change s (2*i.val+2*j.val+2*h) * left v j = _
      rw [show 2*i.val+2*j.val+2*h=2*(i.val+j.val+h) by omega,even]
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change s (2*i.val+(2*j.val+1)+2*h) * right v j = _
      rw [show 2*i.val+(2*j.val+1)+2*h=2*(i.val+j.val+h)+1 by omega,odd,add_mul,
        show i.val+1+j.val+h=i.val+j.val+h+1 by omega]
  have hb (i : Fin m) :
      (hankel s (2*h) (2*m) *ᵥ v) (perm m (.inr i)) =
        row h (left v) i + row h (left v) (i.val+1) + row h (right v) (i.val+1) := by
    rw [Matrix.mulVec, dotProduct, parts]
    unfold row
    congr 1
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change s (2*i.val+1+2*j.val+2*h) * left v j = _
      rw [show 2*i.val+1+2*j.val+2*h=2*(i.val+j.val+h)+1 by omega,odd,add_mul,
        show i.val+1+j.val+h=i.val+j.val+h+1 by omega]
    · apply Finset.sum_congr rfl
      intro j _
      change s (2*i.val+1+(2*j.val+1)+2*h) * right v j = _
      rw [show 2*i.val+1+(2*j.val+1)+2*h=2*(i.val+1+j.val+h) by omega,even]
  constructor
  · intro hv i hi
    have h₁ := ha ⟨i,hi⟩
    have h₂ := hb ⟨i,hi⟩
    rw [hv,Pi.zero_apply] at h₁ h₂
    dsimp only at h₁ h₂
    exact ⟨by linarith, h₁.symm⟩
  · intro hv
    apply ext_zero
    · funext i
      exact (ha i).trans (hv i i.isLt).2
    · funext i
      exact (hb i).trans (by rw [(hv i i.isLt).1]; exact (hv i i.isLt).2)

noncomputable def rot {m : ℕ} (v : Fin (2*m) → ℚ) (j : Fin (2*m)) : ℚ :=
  Sum.elim (right v) (fun i => -left v i - right v i) ((perm m).symm j)

lemma rotL {m : ℕ} (v : Fin (2*m) → ℚ) : left (rot v) = right v := by
  funext i
  simp [left,rot]

lemma rotR {m : ℕ} (v : Fin (2*m) → ℚ) : right (rot v) = fun i => -left v i - right v i := by
  funext i
  simp [right,rot]

lemma rotKer {h m : ℕ} {v : Fin (2*m) → ℚ} (hv : hankel s (2*h) (2*m) *ᵥ v = 0) :
    hankel s (2*h) (2*m) *ᵥ rot v = 0 := by
  have eq (i : ℕ) : row h (right (rot v)) i = -row h (left v) i - row h (right v) i := by
    simp [rotR,row,mul_sub,Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [kernel,rotL]
  intro i hi
  rw [eq,eq]
  obtain ⟨a,b⟩ := kernel.mp hv i hi
  constructor <;> linarith

lemma not_scale {m : ℕ} {v : Fin (2*m) → ℚ} (hv : v ≠ 0) (c : ℚ) :
    rot v ≠ c • v := by
  intro he
  have hc : 1+c+c*c ≠ 0 := by nlinarith [sq_nonneg (2*c+1)]
  have aux (i : Fin m) : left v i = 0 ∧ right v i = 0 := by
    have h₁ : right v i = c * left v i := by
      rw [← rotL v, he]
      rfl
    have h₂ : -left v i - right v i = c * right v i := by
      have := congrFun (rotR v).symm i
      rw [he] at this
      exact this
    rw [h₁] at h₂
    have hx : left v i = 0 := (mul_eq_zero.mp (show (1+c+c*c)*left v i=0 by
      linarith)).resolve_left hc
    exact ⟨hx,by rw [h₁,hx,mul_zero]⟩
  exact hv (ext_zero (funext fun i => (aux i).1) (funext fun i => (aux i).2))

def spare {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :=
  ∀ f : (Fin n → ℚ) →ₗ[ℚ] ℚ, ∃ v ≠ 0, A *ᵥ v = 0 ∧ f v = 0

lemma extra {h m : ℕ} (hz : (hankel s (2*h) (2*m)).det = 0) :
    spare (hankel s (2*h) (2*m)) := by
  obtain ⟨v, hv, hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  intro f
  by_cases hf : f v = 0
  · exact ⟨v,hv,hk,hf⟩
  refine ⟨rot v - (f (rot v) / f v) • v, sub_ne_zero.mpr (not_scale hv _), ?_, ?_⟩
  · rw [Matrix.mulVec_sub,Matrix.mulVec_smul, rotKer hk,hk,smul_zero, sub_zero]
  · rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hf,sub_self]

lemma below {n h : ℕ} (ha : spare (hankel s h (n+1))) :
    (hankel s h n).det = 0 := by
  obtain ⟨v,hv,hk,hf⟩ := ha (LinearMap.proj (Fin.last n))
  change v (Fin.last n) = 0 at hf
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => v i.castSucc,?_,?_⟩
  · intro he
    apply hv
    funext i
    refine Fin.lastCases hf (fun j => ?_) i
    exact congrFun he j
  · funext i
    have he := congrFun hk i.castSucc
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply, Fin.sum_univ_castSucc,hf,
      mul_zero,add_zero,hankel,Fin.val_castSucc] at he
    exact he

lemma above {n h : ℕ} (ha : spare (hankel s h n)) :
    (hankel s h (n+1)).det = 0 := by
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => row h v n
      map_add' := by intros; simp [row,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp [row,Finset.mul_sum,mul_left_comm] }
  obtain ⟨v,hv,hk,hf⟩ := ha f
  change row h v n = 0 at hf
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Fin.snoc v (0:ℚ),?_,?_⟩
  · intro he
    apply hv
    funext i
    simpa using congrFun he i.castSucc
  · funext i
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_castSucc,
      Fin.snoc_last,Fin.snoc_castSucc, mul_zero,add_zero,hankel,Fin.val_castSucc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hf
    · exact congrFun hk j

end DiatomicBlocks

theorem stern_diatomic_even_neighbors (h m : ℕ)
    (hz : (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2*h) (2*m)).det = 0) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2*h) (2*m-1)).det = 0 ∧
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) (2*h) (2*m+1)).det = 0 := by
  have ha := DiatomicBlocks.extra hz
  refine ⟨?_,DiatomicBlocks.above ha⟩
  cases m with
  | zero => simp at hz
  | succ m =>
    rw [show 2*(m+1)-1=2*m+1 by omega]
    rw [show 2*(m+1)=2*m+1+1 by omega] at ha
    exact DiatomicBlocks.below ha
