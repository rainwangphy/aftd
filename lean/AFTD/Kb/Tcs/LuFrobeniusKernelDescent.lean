import AFTD.Prelude

/-!
# lu_frobenius_kernel_descent

Topic: graphs   Node: 4cccdecdd77d

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Finite field descent for the Frobenius determinant tests with extra rows over F. Compare https://ems.press/journals/rsmup/articles/13549914.

Let E/F be a finite extension of finite fields. For a square matrix M over E whose every row occurs among the q-th powers of its rows, with q the order of F, the determinant is nonzero if and only if the only kernel vector with coordinates in F is zero.
-/

namespace LUDescent
open Finset Classical
noncomputable section
variable {F E I : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    [Fintype I] [DecidableEq I] {M : Matrix I I E} {w : I → E}

lemma stable (h : ∀ i, ∃ l, ∀ k, M i k = FiniteField.frobeniusAlgHom F E (M l k))
    (hw : M.mulVec w=0) (s : ℕ) :
    M.mulVec (fun k => w k ^ (Nat.card F ^ s))=0 := by
  induction s with
  | zero => simpa using hw
  | succ s ih =>
    ext i
    obtain ⟨l,hl⟩ := h i
    have z := congrArg (FiniteField.frobeniusAlgHom F E) (congrFun ih l)
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,map_zero,map_sum,map_mul] at z ⊢
    refine (sum_congr rfl fun k _ => ?_).trans z
    simp only [hl,FiniteField.coe_frobeniusAlgHom,pow_succ,Nat.card_eq_fintype_card,pow_mul]

lemma trace (h : ∀ i, ∃ l, ∀ k, M i k = FiniteField.frobeniusAlgHom F E (M l k))
    (hw : M.mulVec w=0) (u : E) :
    M.mulVec (fun k => algebraMap F E (Algebra.trace F E (u*w k)))=0 := by
  have h' : M.mulVec (fun k => u*w k)=0 := by
    change M.mulVec (u • w)=0
    rw [Matrix.mulVec_smul,hw,smul_zero]
  ext i
  simp only [Matrix.mulVec,dotProduct,FiniteField.algebraMap_trace_eq_sum_pow,
    Finset.mul_sum,Pi.zero_apply]
  rw [sum_comm]
  exact sum_eq_zero fun s _ => congrFun (stable h h' s) i

end
end LUDescent

open LUDescent in
theorem lu_frobenius_kernel_descent {F E I : Type} [Field F] [Fintype F] [Field E] [Fintype E]
    [Algebra F E] [Fintype I] [DecidableEq I] (M : Matrix I I E)
    (h : ∀ i, ∃ l, ∀ k, M i k = FiniteField.frobeniusAlgHom F E (M l k)) :
    M.det ≠ 0 ↔ ∀ w : I → F, M.mulVec (fun i => algebraMap F E (w i))=0 → w=0 := by
  constructor
  · intro hn w hw
    have t := Matrix.mulVec_injective_of_det_ne_zero hn (hw.trans M.mulVec_zero.symm)
    exact funext fun i => (algebraMap F E).injective ((congrFun t i).trans (map_zero _).symm)
  intro hf hz
  obtain ⟨w,hw,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
  change w i ≠ 0 at hi
  obtain ⟨x,hx⟩ := Algebra.trace_surjective F E 1
  have t := congrFun (hf _ (LUDescent.trace h hm (x/w i))) i
  simp only [div_mul_cancel₀ _ hi,hx,Pi.zero_apply] at t
  exact one_ne_zero t
