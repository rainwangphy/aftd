import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors

/-!
# stern_diatomic_shift_one_adjacent

Topic: elementary_number_theory   Node: 0a532e5b37ec

Provenance: helper lemma. arXiv:2612.26228 §5.1, Conjecture 5.1 (OP-3911). An auxiliary step in the counting argument.

For every positive integer k at least one of the rational Hankel determinants at shift one and orders 4k and 4k+1 of the diatomic sequence is nonzero.
-/

namespace DiatomicCount
open Matrix LUMoment DiatomicBlocks
noncomputable section

abbrev H (n : ℕ) : ℚ := (hankel s 1 n).det

lemma preceding {n : ℕ} (w : Fin (n+1) → ℚ) (hw : w ≠ 0)
    (hz : hankel s 1 (n+1) *ᵥ w = 0) (hl : w (Fin.last n) = 0) :
    (hankel s 0 (n+1)).det = 0 := by
  let u : Fin n → ℚ := fun i => w i.castSucc
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨Fin.cons (0:ℚ) u,?_,?_⟩
  · intro he
    apply hw
    funext i
    refine Fin.lastCases hl (fun j => ?_) i
    simpa [u] using congrFun he j.succ
  · funext i
    have h := congrFun hz i
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_castSucc,hl,
      mul_zero,add_zero,hankel,Fin.val_castSucc] at h
    simp only [Matrix.mulVec,dotProduct,Pi.zero_apply,Fin.sum_univ_succ,Fin.cons_zero,
      Fin.cons_succ,mul_zero,zero_add,hankel,Fin.val_succ,Nat.add_zero,u]
    simpa only [Nat.add_assoc] using h

lemma consecutive (k : ℕ) (hk : 1 ≤ k) : H (4*k) ≠ 0 ∨ H (4*k+1) ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv,hk₁⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.1
  obtain ⟨w,hw,hk₂⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h.2
  apply stern_diatomic_unshifted_lift k hk
  by_cases hl : w (Fin.last (4*k))=0
  · exact preceding w hw hk₂ hl
  let u : Fin (4*k+1) → ℚ := Fin.snoc v (0:ℚ)
  let A := hankel s 1 (4*k+1)
  have hu (i : Fin (4*k)) : (A *ᵥ u) i.castSucc = 0 := by
    simp only [A,u,Matrix.mulVec,dotProduct,Fin.sum_univ_castSucc,Fin.snoc_last,
      Fin.snoc_castSucc,mul_zero,add_zero,hankel,Fin.val_castSucc]
    exact congrFun hk₁ i
  have hs : A.transpose = A := by
    ext i j
    simp only [Matrix.transpose_apply,A,hankel,Nat.add_comm j.val i.val]
  have hx := Matrix.dotProduct_transpose_mulVec A w u
  change A *ᵥ w = 0 at hk₂
  rw [hs,hk₂,dotProduct_zero,dotProduct,Fin.sum_univ_castSucc] at hx
  simp only [hu,mul_zero,Finset.sum_const_zero,zero_add] at hx
  apply preceding u _ _ (by simp [u])
  · intro e
    apply hv
    funext i
    simpa [u] using congrFun e i.castSucc
  · funext i
    exact Fin.lastCases ((mul_eq_zero.mp hx).resolve_left hl) hu i

end
end DiatomicCount

theorem stern_diatomic_shift_one_adjacent (k : ℕ) (hk : 1 ≤ k) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*k)).det ≠ 0 ∨
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ)) 1 (4*k+1)).det ≠ 0 :=
  DiatomicCount.consecutive k hk
