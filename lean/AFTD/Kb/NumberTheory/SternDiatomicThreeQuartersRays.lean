import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRayCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRaySlope
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicRedoublingRays
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences

/-!
# stern_diatomic_three_quarters_rays

Topic: elementary_number_theory   Node: 109514404e53

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For every natural m there is one residue e modulo four such that, for all natural j outside that residue and all natural r, the ordinary rational diatomic Hankel determinant at shift 2^(r+3) and order 2^(r+2) times (1024(m+1)·4^j−1), plus one, is nonzero.
-/

namespace DiatomicCurve
open DiatomicBatch DiatomicRatioScale DiatomicRay
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4200
local notation "R" => ZMod 2048

def f (m j : ℕ) : R:=ray m (8+2*j) 10
lemma recurrence (m j : ℕ) :
    (f m (j+2)-f m (j+1))-(f m (j+1)-f m j)=32*f m j := by
  unfold f
  rw [show 8+2*(j+2)=8+2*j+4 by omega,show 8+2*(j+1)=8+2*j+2 by omega]
  exact curved m _ (by omega)
lemma starts {m i : ℕ} (hi : f m i=0) : 2*f m (i+1)=1024 := by
  have h := congrArg (cut 10 9 (by decide)) hi
  unfold f at h ⊢
  rw [reduceRay,map_zero] at h
  have t:=DiatomicRayStep.slope m (8+2*i) (by omega) (by rw [h];exact dvd_zero _)
  rw [h,sub_zero] at t
  have q : (2:A 10)^10 ∣ DiatomicRatioScale.ray m (8+2*i+2) 10-512 := by
    apply recover (cut 10 9 (by decide)) (by decide)
    rw [map_sub,reduceRay,map_ofNat,t,sub_self]
    exact dvd_zero _
  obtain ⟨x,hx⟩:=q
  change _=(1024:R)*x at hx
  rw [show 8+2*(i+1)=8+2*i+2 by omega,sub_eq_iff_eq_add.mp hx,
    mul_add,←mul_assoc,show (2:R)*1024=0 by decide,zero_mul,zero_add]
  decide
lemma linearRay {m i : ℕ} (hi : f m i=0) (j : ℕ) :
    f m (i+j)=(j:R)*f m (i+1) ∧ f m (i+j+1)=((j:R)+1)*f m (i+1) := by
  have e : (32:R)*f m (i+1)=0 := by
    rw [show (32:R)=16*2 by decide,mul_assoc,starts hi]
    decide
  induction j with
  | zero => simp [hi]
  | succ j ih =>
    rw [Nat.cast_succ,←Nat.add_assoc]
    refine ⟨ih.2,?_⟩
    have z:=recurrence m (i+j)
    rw [ih.1,ih.2,mul_left_comm (32:R),e,mul_zero] at z
    linear_combination z
lemma period {x : R} (h : 2*x=1024) {j : ℕ} (hj : (j:R)*x=0) : 4∣j := by
  have e : (2048:ℕ) ∣ 2*x.val+1024 := by
    apply (ZMod.natCast_eq_zero_iff _ 2048).mp
    push_cast
    rw [ZMod.natCast_zmod_val,h]
    decide
  have q : (2048:ℕ) ∣ j*x.val := by
    apply (ZMod.natCast_eq_zero_iff _ 2048).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    exact hj
  have u:=x.val_lt
  rcases (show x.val=512 ∨ x.val=1536 by omega) with g|g <;> rw [g] at q <;> omega
lemma residue {m i j : ℕ} (hi : f m i=0) (hj : f m j=0) (h : i≤j) :
    i%4=j%4 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
  have u:=period (starts hi) ((linearRay hi k).1.symm.trans hj)
  omega
lemma skipOne (m : ℕ) : ∃ e : ℕ, e<4 ∧ ∀ j, j%4≠e → f m j≠0 := by
  by_cases h : ∃ i, f m i=0
  · obtain ⟨i,hi⟩:=h
    refine ⟨i%4,by omega,?_⟩
    intro j hj hz
    rcases le_total i j with g|g
    · exact hj (residue hi hz g).symm
    exact hj (residue hz hi g)
  exact ⟨0,by decide,fun j _ h0=>h ⟨j,h0⟩⟩

lemma grid (x r : ℕ) (hx : 0<x) (h : Q 10 (512*x)≠0) :
    (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) (2^(r+3))
      (2^(r+2)*(256*x-1)+1)).det ≠ 0 := by
  have hn : gap (512*x-2)≠0:=by
    intro e
    apply h
    rw [raw,e,Int.cast_zero,zero_mul]
  have nz:=DiatomicHalf.transfer 4 (512*x-2) hn
  intro hz
  have v:=(stern_diatomic_half_grid_equivalence r (256*x-1)).mp hz
  rw [show 4*(256*x-1)+1=2*(512*x-2)+1 by omega,show 8=2*4 by rfl] at v
  rcases (DiatomicBlocks.odd_iff 4 (512*x-2)).mp v with g|g
  · obtain ⟨j,hj,_⟩:=(stern_diatomic_fourth_shift_vanishing_iff _).mp g
    omega
  exact nz g
end
end DiatomicCurve

theorem stern_diatomic_three_quarters_rays (m : ℕ) :
    ∃ e : ℕ, e<4 ∧ ∀ j r : ℕ, j%4≠e →
      (LUMoment.hankel (fun i => (sternDiatomic i:ℚ)) (2^(r+3))
        (2^(r+2)*(1024*(m+1)*4^j-1)+1)).det ≠ 0 := by
  obtain ⟨e,he,h⟩:=DiatomicCurve.skipOne m
  refine ⟨e,he,fun j r hj=>?_⟩
  rw [show 1024*(m+1)*4^j=256*(4*(m+1)*4^j) by ring]
  apply DiatomicCurve.grid _ _ (by positivity)
  have g:=h j hj
  unfold DiatomicCurve.f DiatomicRatioScale.ray at g
  rw [show DiatomicBatch.order m (8+2*j+1)=512*(4*(m+1)*4^j) by
    unfold DiatomicBatch.order
    rw [pow_succ,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    ring] at g
  exact g
