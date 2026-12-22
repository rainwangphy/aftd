import AFTD.Prelude
import AFTD.Kb.Tcs.SternShiftedHankelX
import AFTD.Kb.Tcs.SternShiftedHankelY
import AFTD.Kb.NumberTheory.SternDiatomicShiftOnePrecision
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedFilterModEight
import AFTD.Kb.NumberTheory.SternDiatomicFilteredEvenDiscriminant
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.SternShiftedHankel
import AFTD.Kb.Tcs.C
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# diatomic_shifted_pair_integral_reduction

Topic: elementary_number_theory   Node: 0047aa6a977d

Provenance: helper lemma. Part of the moment reduction for stern_shifted_hankel_pair_base_distribution, OP-3911. The shift-one determinants are from arXiv:2612.26228, Section 5.1. Experiments 73251 and 73257.

For k≥1, the two normalized shift-one determinants X_k and Y_k are the integer quotients by two of the determinants of the leading principal blocks of sizes 4k−2 and 4k−1 in the corrected integral matrix A of order 4k. At order 4k+2 the shift-one determinant equals 2^(4k) times det A.
-/

namespace DiatomicReduction
open Matrix LUMoment DiatomicDisc DiatomicPrecision
noncomputable section
set_option maxHeartbeats 1700000

def head : Matrix (Fin 2) (Fin 2) ℤ := !![1,1;1,2]
def left : Matrix (Fin 2) (Fin 2) ℤ := !![2,-1;-1,1]
def leg (n : ℕ) : Matrix (Fin 2) (Fin n) ℤ := Matrix.of fun i j => 2*t (i.val+j.val+1)
def box (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => 2*DiatomicEight.twice (i.val+j.val+1)
def frame (n : ℕ) := fromBlocks head (leg n) (leg n)ᵀ (box n)

lemma corrected (n : ℕ) :
    box n - (leg n)ᵀ * left * leg n = (2:ℤ) • A n := by
  ext i j
  simp only [box,leg,Matrix.of_apply,Matrix.sub_apply,mul_apply,transpose_apply,Fin.sum_univ_two,
    Matrix.smul_apply,smul_eq_mul,Fin.val_one,Fin.val_zero,zero_add,A]
  norm_num [left,DiatomicEight.twice,DiatomicRep.b,DiatomicLift.t,t,Nat.add_comm 1 i.val, Nat.add_comm 1 j.val, Nat.add_assoc]
  ring

lemma determinant (n : ℕ) : (frame n).det=2^n*(A n).det := by
  let : Invertible head := ⟨left,by ext i j;fin_cases i <;> fin_cases j <;>
    norm_num [head,left,mul_apply,Fin.sum_univ_two,one_apply],by
      ext i j;fin_cases i <;> fin_cases j <;> norm_num [head,left,mul_apply,Fin.sum_univ_two,one_apply]⟩
  rw [frame,det_fromBlocks₁₁,show ⅟head=left from rfl,show head.det=1 by
    norm_num [head,det_fin_two],corrected,det_smul,Fintype.card_fin,one_mul]

lemma convertBlock (n : ℕ) :
    border (corner 1) (bar 1 n) (base 1 n)=DiatomicEight.cast.mapMatrix (frame n) := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have b : sD 1=1:=by simp [sD,sternDiatomic]
      have c : sD 2=1:=(evS 1).trans b
      have d : sD 3=2:=by rw [show 3=2*1+1 by decide,odS,b,show 1+1=2 by rfl,c];norm_num
      change sD (i.val+j.val+1)=DiatomicEight.cast (head i j)
      fin_cases i <;> fin_cases j <;> norm_num [head,b,c,d]
    | inr j =>
      change tD (i.val+j.val+1)=DiatomicEight.cast (leg n i j)
      exact DiatomicEight.fullT _
  | inr i =>
    cases j with
    | inl j =>
      change tD (j.val+i.val+1)=DiatomicEight.cast (leg n j i)
      exact DiatomicEight.fullT _
    | inr j =>
      change uD (i.val+j.val+1)=DiatomicEight.cast (box n i j)
      exact DiatomicEight.fullU _

lemma raw (n : ℕ) : sternShiftedHankel (n+2) = 2^n*(A n).det := by
  have e : DiatomicEight.cast.mapMatrix (hankel s 1 (n+2))=hankel sD 1 (n+2) := by
    ext i j
    simp [hankel,s,sD,DiatomicEight.cast]
  apply (Int.cast_injective (α:=ℂ))
  change DiatomicEight.cast (hankel s 1 (n+2)).det = DiatomicEight.cast _
  rw [RingHom.map_det,e,detBorder,convertBlock,←RingHom.map_det,determinant]

lemma norm (n : ℕ) : sternShiftedHankel (n+2)/(2:ℤ)^(n+1) = (A n).det/2 := by
  rw [raw,pow_succ,←Int.ediv_ediv_of_nonneg (by positivity),
    Int.mul_ediv_cancel_left _ (by positivity)]

end
end DiatomicReduction

open DiatomicPrecision in
theorem diatomic_shifted_pair_integral_reduction (k : ℕ) (hk : 1 ≤ k) :
    sternShiftedHankelX k = (A (4*k-2)).det / 2 ∧
    sternShiftedHankelY k = (A (4*k-1)).det / 2 ∧
    sternShiftedHankel (4*k+2) = (2:ℤ)^(4*k)*(A (4*k)).det := by
  refine ⟨?_,?_, DiatomicReduction.raw _⟩
  · have e := DiatomicReduction.norm (4*k-2)
    rw [show 4*k-2+2=4*k by omega,show 4*k-2+1=4*k-1 by omega] at e
    exact e
  · have e := DiatomicReduction.norm (4*k-1)
    rw [show 4*k-1+2=4*k+1 by omega,show 4*k-1+1=4*k by omega] at e
    exact e
