import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDoublePair
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor

/-!
# stern_diatomic_second_shift_even

Topic: elementary_number_theory   Node: 1a05b614e28f

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjectures 5.1 and 5.2 (OP-3911). An intermediate step for the dyadic shift problem.

Let H(h,n) be the determinant over the rationals of the n by n matrix with entries s(i+j+h), using zero-based row and column indices for the diatomic sequence s. In LUMoment.hankel s h n the first numerical argument is the shift h and the second is the order n. For every natural m the determinant H(2,2m) is nonzero.
-/

namespace DiatomicOrigin
open Matrix hiding row
open LUMoment DiatomicBlocks

lemma prev_border {n : ℕ} (ha : spare (hankel s 2 n)) : (hankel s 0 (n+1)).det = 0 := by
  let f : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => row 1 v 0
      map_add' := by intros; simp [row,mul_add,Finset.sum_add_distrib]
      map_smul' := by intros; simp [row,Finset.mul_sum,mul_left_comm] }
  obtain ⟨v,hv,hk,hf⟩ := ha f
  change row 1 v 0 = 0 at hf
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Fin.cons (0:ℚ) v,?_,?_⟩
  · intro he
    apply hv
    funext i
    simpa using congrFun he i.succ
  · funext i
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,mul_zero,zero_add,hankel,Fin.val_succ,Nat.add_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [row,Fin.val_zero,Nat.zero_add] using hf
    · have eq (k : Fin n) : j.succ.val + (k.val+1)=j.val+k.val+2 := by simp; omega
      simp only [eq]
      exact congrFun hk j

end DiatomicOrigin

theorem stern_diatomic_second_shift_even (m : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 2 (2*m)).det ≠ 0 := by
  obtain ⟨k,he|ho⟩ : ∃ k, m=2*k ∨ m=2*k+1 := ⟨m/2,by omega⟩
  · by_cases hk : k=0
    · subst k; subst m; simp
    intro hz
    have hs := DiatomicOrigin.prev_border (DiatomicBlocks.extra (h:=1) (m:=m) hz)
    rw [show 2*m=4*k by omega] at hs
    exact stern_diatomic_unshifted_lift k (by omega) hs
  · by_cases hk : k=0
    · rw [show 2*m=2 by omega]
      obtain ⟨_,_,e2,e3,e4,_⟩ := DiatomicBlocks.small
      norm_num [Matrix.det_fin_two,LUMoment.hankel,e2,e3,e4]
    exact stern_diatomic_hankel_binary_windows 0 k 2 (2*m) (by omega) (by decide)
      (.inr (by simp; omega))
