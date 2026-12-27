import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRayDistribution
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRayCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRaySlope
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicRedoublingRays
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingSlope
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic

/-!
# stern_diatomic_quadrupling_ray_separation

Topic: elementary_number_theory   Node: 4ea183c5862f

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Distribution of the normalized gap determinant and its consequences for the dyadic half-grid.

For natural m,t,r,a with t+10 at most 2^(r+1) and a at least (t+11)(r+1), there is a single class modulo 2^(t+1) such that outside this class of indices j the rational diatomic Hankel determinant at shift 2^(d+3) and order 2^(d+2) times (2^(a+2)(m+1)·4^j−1), plus one, is nonzero simultaneously at every natural d.
-/

namespace DiatomicTail
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4400
variable (S : Scaling)
include S
lemma exclude (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) :
    ∃ e, e<2^(t+1) ∧ ∀ j : ℕ, j%2^(t+1)≠e → ray m (a+2*j) (t+9)≠0 := by
  by_cases h : ∃ i, ray m (a+2*i) (t+9)=0
  · obtain ⟨i,hi⟩:=h
    refine ⟨i%2^(t+1),Nat.mod_lt _ (by positivity),?_⟩
    have same (u v : ℕ) (hu : ray m (a+2*u) (t+9)=0)
        (hv : ray m (a+2*v) (t+9)=0) (h : u≤v) : v%2^(t+1)=u%2^(t+1) := by
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
      rw [mul_add,←add_assoc] at hv
      have x:=congrArg (cut (t+9) 9 (by omega)) hu
      rw [reduceRay,map_zero] at x
      have lo : Low m (a+2*u):=by
        unfold Low
        rw [x]
        exact dvd_zero _
      have d:=(equalIff S m t r _ hp (by omega) lo k).mp (hv.trans hu.symm)
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd d,add_zero,Nat.mod_mod]
    intro j hj hz
    rcases le_total i j with l|l
    · exact hj (same i j hi hz l)
    exact hj (same j i hz hi l).symm
  exact ⟨0,by positivity,fun j _ h0=>h ⟨j,h0⟩⟩
end
end DiatomicTail
namespace DiatomicTail
open DiatomicBatch DiatomicRatioScale DiatomicRay
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 4400
lemma gridAny (p : ℕ) (x r : ℕ) (hx : 0<x) (h : Q p (512*x)≠0) :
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

lemma fullRays (S : Scaling) (m t r a : ℕ) (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) :
    ∃ e : ℕ, e<2^(t+1) ∧ ∀ j d : ℕ, j%2^(t+1)≠e →
      (LUMoment.hankel (fun i => (sternDiatomic i:ℚ)) (2^(d+3))
        (2^(d+2)*(2^(a+2)*(m+1)*4^j-1)+1)).det ≠ 0 := by
  have a6 : 6≤a := by nlinarith
  obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le' a6
  obtain ⟨e,he,h⟩:=exclude S m t r _ hp ha
  refine ⟨e,he,fun j d hj=>?_⟩
  rw [show 2^(u+6+2)*(m+1)*4^j=256*(2^u*(m+1)*4^j) by
    rw [pow_add,pow_add];ring]
  apply gridAny (t+9) _ _ (by positivity)
  have g:=h j hj
  unfold DiatomicRatioScale.ray at g
  rw [show order m (u+6+2*j+1)=512*(2^u*(m+1)*4^j) by
    unfold order
    rw [pow_succ,pow_add,pow_add,pow_mul,show (2:ℕ)^2=4 by decide]
    ring] at g
  exact g
end
end DiatomicTail

theorem stern_diatomic_quadrupling_ray_separation (m t r a : ℕ)
    (hp : t+10≤2^(r+1)) (ha : (t+11)*(r+1)≤a) :
    ∃ e : ℕ, e<2^(t+1) ∧ ∀ j d : ℕ, j%2^(t+1)≠e →
      (LUMoment.hankel (fun i => (sternDiatomic i:ℚ)) (2^(d+3))
        (2^(d+2)*(2^(a+2)*(m+1)*4^j-1)+1)).det ≠ 0 := by
  exact DiatomicTail.fullRays DiatomicTail.law m t r a hp ha
