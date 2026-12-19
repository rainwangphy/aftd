import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGapCenters
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicBinaryPeriod
import AFTD.Kb.NumberTheory.SternDiatomicFilteredPowers
import AFTD.Kb.NumberTheory.SternDiatomicFilteredBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicRelation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift

/-!
# stern_diatomic_filtered_half_grid

Topic: elementary_number_theory   Node: bbd947dc134d

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Intermediate reduction for the dyadic shift criterion.

For all natural a and m, the rational Hankel determinant on the sum of three consecutive diatomic values at shift 2^(a+3) and order 2^(a+2) m is nonzero.
-/

namespace DiatomicHalf
open LUMoment DiatomicBinary
noncomputable section
set_option maxHeartbeats 1200000
abbrev ok := DiatomicSecond.regular
lemma repeatB (a h m k : ℕ) (hh : h ≤ 2^(a+1)) (ht : ok h m) : ok h (4*2^a*k+m) := by
  induction k with
  | zero => simpa
  | succ k ih =>
    rw [show 4*2^a*(k+1)+m=4*2^a*k+m+4*2^a by ring]
    exact mt (stern_diatomic_binary_period a h _ hh).1.mp ih

lemma small : ok 4 2 ∧ ok 8 4 := by
  constructor
  · obtain ⟨_,_,_,_,h4,h5,h6,h7,h8⟩ := DiatomicBlocks.small
    change (hankel b 4 2).det≠0
    rw [Matrix.det_fin_two]
    norm_num [hankel,b,half,h4,h5,h6,h7,h8]
    decide
  intro hz
  obtain ⟨v,hv,he⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hz
  apply hv
  apply DiatomicCycle.reg8
  intro i hi
  have e:=congrFun he ⟨i,hi⟩
  simpa only [DiatomicCycle.B,Matrix.mulVec,dotProduct,Pi.zero_apply,hankel,
    show ∀ j : ℕ,i+j+8=i+8+j by intros;omega,
    show ∀ j : ℕ,8+i+j=i+8+j by intros;omega] using e

lemma left (a k : ℕ) : ok (2^(a+3)) (2^(a+2)*(4*k+1)) := by
  cases a with
  | zero =>
    rw [show 2^(0+2)*(4*k+1)=4*2^2*k+4 by ring]
    exact repeatB 2 8 4 k (by decide) small.2
  | succ a =>
    have h := repeatB 1 4 2 k (by decide) small.1
    rw [show (2:ℕ)^(a+1+3)=2^(a+2)*4 by ring,
      show 2^(a+1+2)*(4*k+1)=2^(a+2)*(4*2^1*k+2) by ring]
    exact stern_diatomic_binary_regular_dilation _ _ a h

lemma transfer (h n : ℕ) (g : (hankel (fun j => (half j : ℤ)) h n).det≠0) :
    (hankel DiatomicBlocks.t h n).det ≠ 0 := by
  have e : hankel DiatomicBlocks.t h n =
      (2:ℚ) • (Int.castRingHom ℚ).mapMatrix (hankel (fun j => (half j : ℤ)) h n) := by
    ext i j
    simp [hankel,DiatomicBlocks.t,DiatomicBlocks.s]
    exact_mod_cast twice _
  rw [e,Matrix.det_smul,←RingHom.map_det]
  apply mul_ne_zero (pow_ne_zero _ (by decide : (2:ℚ)≠0))
  exact (map_ne_zero_iff _ (show Function.Injective (Int.castRingHom ℚ) from
    fun x y e => Int.cast_injective e)).mpr g
end
end DiatomicHalf

theorem stern_diatomic_filtered_half_grid (a m : ℕ) :
    (LUMoment.hankel (fun j => (sternDiatomic j : ℚ) + sternDiatomic (j+1) +
      sternDiatomic (j+2)) (2^(a+3)) (2^(a+2)*m)).det ≠ 0 := by
  obtain ⟨k,rfl|rfl|rfl|rfl⟩ :
      ∃ k, m=4*k ∨ m=4*k+1 ∨ m=4*k+2 ∨ m=4*k+3 := ⟨m/4,by omega⟩
  · by_cases h : k=0
    · rw [h,mul_zero,mul_zero,Matrix.det_isEmpty]
      exact one_ne_zero
    apply stern_diatomic_filtered_binary_windows (a+2) k _ _ (by omega) le_rfl
    right
    ring
  · exact DiatomicBinary.transferG _ _ (DiatomicHalf.left a k)
  · apply stern_diatomic_filtered_binary_windows (a+2) (k+1) _ _ (by omega) le_rfl
    left
    ring
  exact DiatomicHalf.transfer _ _ (stern_diatomic_filtered_gap_centers k a)
