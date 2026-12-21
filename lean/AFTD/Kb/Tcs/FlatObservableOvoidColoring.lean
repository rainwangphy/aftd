import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableOvoidScalarCompression
import AFTD.Kb.Tcs.FlatObservableOvoidFamilyExists
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# flat_observable_ovoid_coloring

Topic: quantum   Node: 5d130a1a9448

Provenance: helper lemma. OP-4066. Attainment in the coloring theorem by the finite-field construction of flat_observable_ovoid_family_exists.

For every positive integer k, let r=4^k and m=(2^k−1)(4^k+1). There exist m traceless Hermitian complex r by r matrices A i with trace(A i times A j) equal to the Kronecker delta, and a positive real c with sum over i of (xᴴ A i x)² equal to c times (xᴴ x)² for every complex column x of length r. There also exist 2^k Hermitian projections P s summing to the identity with P s times A i times P s a complex scalar multiple of P s for every i and s.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace QOvoid
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable (χ : AddChar F ℂ) {r m : ℕ}

def level (e : Fin r ≃ V F) (w : F) : Matrix (Fin r) (Fin r) ℂ :=
  diagonal (fun i => if (e i).1 = w then (1:ℂ) else 0)

lemma level_prop (e : Fin r ≃ V F) (w : F) :
    (level e w).IsHermitian ∧ level e w * level e w = level e w := by
  constructor
  · change (level e w)ᴴ=level e w
    simp [level,Function.comp_def]
  · rw [level,diagonal_mul_diagonal]
    simp

lemma level_sum {q : ℕ} (e : Fin r ≃ V F) (f : Fin q ≃ F) :
    ∑ s, level e (f s) = 1 := by
  rw [Equiv.sum_comp f (level e)]
  ext i j
  by_cases eq : i=j
  · subst j
    simp [level,Matrix.sum_apply]
  · simp [level,Matrix.sum_apply,diagonal_apply,Matrix.one_apply,eq]

lemma level_entry (t w : F) (ht : χ t = -1) (x y i j : V F)
    (h : good χ t x y) (hi : i.1 = w) (hj : j.1 = w) :
    W χ (x,y) i j = if i=j then (if x=0 then χ (w*y.1) else 0) else 0 := by
  simp only [W,of_apply]
  by_cases ez : x=0
  · subst x
    have e := h i.2
    have z : move i.2 (0:V F) = (0,i.2) := by simp [move]
    rw [arg,z,show phase t i.2 (0:V F) = 0 by simp [phase],zero_add] at e
    simp only [dot,zero_mul,zero_add] at e
    have f : χ (dot i y) = χ (w*y.1) := by
      rw [dot,hi,AddChar.map_add_eq_mul,e,mul_one]
    simp [f,dot_zero,root,AddChar.map_zero_eq_one,zero_iff]
  · have hn : ¬i+j=x := by
      intro g
      exact ez (left0 χ t ht x y h (by rw [← g];simp [hi,hj,CharTwo.add_self_eq_zero]))
    simp [hn,ez]

lemma level_compress (t w : F) (ht : χ t = -1)
    (e : Fin r ≃ V F) (p : ↥((domain χ t).erase 0)) :
    ∃ a : ℂ, level e w * basis χ e p * level e w = a • level e w := by
  obtain ⟨⟨x,y⟩,hp⟩ := p
  have h := (mem_domain χ t x y).mp (mem_erase.mp hp).2
  refine ⟨(Fintype.card F:ℂ)⁻¹ * (if x=0 then χ (w*y.1) else 0),?_⟩
  ext i j
  simp only [level,diagonal_mul,mul_diagonal,basis,Matrix.smul_apply,
    smul_eq_mul,Matrix.submatrix_apply,diagonal_apply]
  by_cases hi : (e i).1 = w
  · by_cases hj : (e j).1 = w
    · rw [level_entry χ t w ht x y _ _ h hi hj]
      by_cases he : i=j <;> simp [hi,hj,he]
    · have he : i ≠ j := by rintro rfl; contradiction
      simp [he,hj]
  · by_cases he : i=j
    · subst j; simp [hi]
    · simp [hi,he]
end
end QOvoid

theorem flat_observable_ovoid_coloring :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (A : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ) (c : ℝ)
        (P : Fin (2^k) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ),
      0 < c ∧ (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
      (∀ x : Matrix (Fin (4^k)) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
        (c:ℂ) * ((x.conjTranspose * x) () ())^2) ∧
      (∀ s, (P s).IsHermitian) ∧ (∀ s, P s*P s=P s) ∧ (∑ s,P s = 1) ∧
      ∀ s i, ∃ a : ℂ, P s * A i * P s = a • P s := by
  intro k hk
  classical
  let F := GaloisField 2 k
  letI : Fintype F := Fintype.ofFinite F
  let χ := AddChar.FiniteField.primitiveChar_to_Complex F
  have hχ : χ.IsPrimitive := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F
  obtain ⟨t,ht⟩ := QOvoid.neg_exists χ hχ
  have hq : Fintype.card F = 2^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 k (by omega)
  have hr : 4^k = Fintype.card F ^ 2 := by
    rw [hq,← pow_mul,mul_comm,pow_mul]; rfl
  have hv : Fintype.card (QOvoid.V F) = 4^k := by rw [hr, Fintype.card_prod,sq]
  let e := (Fintype.equivFinOfCardEq hv).symm
  have hD := QOvoid.count χ hχ t ht e hr
  rw [hq] at hD
  let d := (Fintype.equivFinOfCardEq hD).symm
  obtain ⟨hc,ha,hb,hg,hf⟩ := QOvoid.family χ hχ t ht e d
  let f := (Fintype.equivFinOfCardEq hq).symm
  exact ⟨_,_,fun s => QOvoid.level e (f s),hc,ha,hb,hg,hf,
    fun s => (QOvoid.level_prop e (f s)).1,fun s => (QOvoid.level_prop e (f s)).2,
    QOvoid.level_sum e f,fun s i => QOvoid.level_compress χ t (f s) ht e (d i)⟩
