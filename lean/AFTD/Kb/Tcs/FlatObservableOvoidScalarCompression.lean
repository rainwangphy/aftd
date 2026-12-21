import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableOvoidFamilyExists
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# flat_observable_ovoid_scalar_compression

Topic: quantum   Node: f7ac2a8566a6

Provenance: helper lemma. Sharpness of the OP-4066 scalar compression theorem using the construction in flat_observable_ovoid_family_exists.

For each natural k at least one, there exist (2^k−1)(4^k+1) traceless Hermitian complex matrices A i of size 4^k by 4^k with trace(A i times A j) equal to the Kronecker delta, a positive real c such that the sum of (xᴴ A i x)² is c(xᴴ x)² for all complex columns x of length 4^k, and a Hermitian complex matrix P of that size with P²=P and trace 2^k such that for every i, P times A i times P is some complex scalar multiple of P.
-/

open scoped Matrix ComplexConjugate
open Matrix Finset
namespace QOvoid
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
variable (χ : AddChar F ℂ) {r m : ℕ}

lemma left0 (t : F) (ht : χ t = -1) (x y : V F)
    (h : good χ t x y) (hx : x.1 = 0) : x = 0 := by
  by_cases e : x.2 = 0
  · exact Prod.ext hx e
  have f : move x.2⁻¹ x = 0 := by
    apply Prod.ext
    · simp [move,hx]
    · change (x.2⁻¹)^2*x.2+x.2⁻¹ = 0
      rw [sq,mul_assoc,inv_mul_cancel₀ e,mul_one,CharTwo.add_self_eq_zero]
  have ez := h x.2⁻¹
  rw [arg,f,dot_zero,add_zero,phase,inv_mul_cancel₀ e,one_pow,mul_one,ht] at ez
  norm_num at ez

def slice (e : Fin r ≃ V F) : Matrix (Fin r) (Fin r) ℂ :=
  diagonal (fun i => if (e i).1 = 0 then (1:ℂ) else 0)

lemma slice_prop (e : Fin r ≃ V F) :
    (slice e).IsHermitian ∧ slice e * slice e = slice e ∧ (slice e).trace=Fintype.card F := by
  refine ⟨?_,?_,?_⟩
  · change (slice e)ᴴ=slice e
    simp [slice,Function.comp_def]
  · rw [slice,diagonal_mul_diagonal]
    simp
  · rw [slice,trace_diagonal]
    rw [Equiv.sum_comp e (fun x => if x.1=0 then (1:ℂ) else 0),Fintype.sum_prod_type,Finset.sum_comm]
    simp

lemma slice_entry (t : F) (ht : χ t = -1) (x y i j : V F)
    (h : good χ t x y) (hi : i.1 = 0) (hj : j.1 = 0) :
    W χ (x,y) i j = if i=j then (if x=0 then 1 else 0) else 0 := by
  simp only [W,of_apply]
  by_cases ez : x=0
  · subst x
    have e := h i.2
    have z : move i.2 (0:V F) = i := by
      apply Prod.ext <;> simp [move,hi]
    rw [arg,z,show phase t i.2 (0:V F) = 0 by simp [phase],zero_add] at e
    simp [e,dot_zero,root,AddChar.map_zero_eq_one,zero_iff]
  · have hn : ¬i+j=x := by
      intro g
      exact ez (left0 χ t ht x y h (by rw [← g];simp [hi,hj]))
    simp [hn,ez]

lemma slice_compress (t : F) (ht : χ t = -1)
    (e : Fin r ≃ V F) (p : ↥((domain χ t).erase 0)) :
    ∃ a : ℂ, slice e * basis χ e p * slice e = a • slice e := by
  obtain ⟨⟨x,y⟩,hp⟩ := p
  have h := (mem_domain χ t x y).mp (mem_erase.mp hp).2
  refine ⟨(Fintype.card F:ℂ)⁻¹ * (if x=0 then 1 else 0),?_⟩
  ext i j
  simp only [slice,diagonal_mul,mul_diagonal,basis,Matrix.smul_apply,
    smul_eq_mul,Matrix.submatrix_apply,diagonal_apply]
  by_cases hi : (e i).1 = 0
  · by_cases hj : (e j).1 = 0
    · rw [slice_entry χ t ht x y _ _ h hi hj]
      by_cases he : i=j <;> simp [hi,hj,he]
    · have he : i ≠ j := by rintro rfl; contradiction
      simp [he,hj]
  · by_cases he : i=j
    · subst j; simp [hi]
    · simp [hi,he]
end
end QOvoid

theorem flat_observable_ovoid_scalar_compression :
    ∀ k : ℕ, 1 ≤ k →
      ∃ (A : Fin ((2^k - 1)*(4^k+1)) → Matrix (Fin (4^k)) (Fin (4^k)) ℂ) (c : ℝ)
        (P : Matrix (Fin (4^k)) (Fin (4^k)) ℂ),
      0 < c ∧ (∀ i, (A i).IsHermitian) ∧ (∀ i, (A i).trace = 0) ∧
      (∀ i j, (A i * A j).trace = if i = j then 1 else 0) ∧
      (∀ x : Matrix (Fin (4^k)) Unit ℂ, ∑ i, ((x.conjTranspose * A i * x) () ())^2 =
        (c:ℂ) * ((x.conjTranspose * x) () ())^2) ∧
      P.IsHermitian ∧ P*P=P ∧ P.trace = (↑(2^k : ℕ) : ℂ) ∧
      ∀ i, ∃ a : ℂ, P * A i * P = a • P := by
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
  obtain ⟨pa,pb,pc⟩ := QOvoid.slice_prop e
  rw [hq] at pc
  exact ⟨_,_,QOvoid.slice e,hc,ha,hb,hg,hf,pa,pb,pc,fun i =>
    QOvoid.slice_compress χ t ht e (d i)⟩
