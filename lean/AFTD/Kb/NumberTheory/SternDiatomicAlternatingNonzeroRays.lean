import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRaySlope
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicHalfGridEquivalence
import AFTD.Kb.NumberTheory.SternDiatomicFourthShiftVanishingIff
import AFTD.Kb.NumberTheory.SternDiatomicRedoublingRays
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicDyadicReduction
import AFTD.Kb.NumberTheory.SternDiatomicOddOrderFactor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredHalfGrid
import AFTD.Kb.Tcs.G

/-!
# stern_diatomic_alternating_nonzero_rays

Topic: elementary_number_theory   Node: b6816083782c

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Uniform choice of a nonvanishing subsequence of quadruplings.

For each natural m there is a single exponent e, zero or one, such that simultaneously for all natural k and r the ordinary rational diatomic Hankel determinant with shift 2^(r+3) and order 2^(r+2) times (256(m+1)·4^e·16^k−1), plus one, is nonzero.
-/

namespace DiatomicAlternation
open DiatomicBatch DiatomicRatioScale DiatomicRay
noncomputable section
set_option maxHeartbeats 1500000
local notation "R" => ZMod 1024
def ratio (m j : ℕ) : R := Q 9 (512*((m+1)*4^j))
lemma jump (m j : ℕ) (h : (64:R) ∣ ratio m j) :
    ratio m (j+1)-ratio m j=512 := by
  let n:=(m+1)*4^j-1
  have e : n+1=(m+1)*4^j:=Nat.sub_add_cancel (show 0<(m+1)*4^j by positivity)
  have t : (64:R) ∣ Q 9 (512*(n+1)) → Q 9 (4*(512*(n+1))) - Q 9 (512*(n+1))=512 :=
    stern_diatomic_filtered_ray_slope n
  rw [e,show 4*(512*((m+1)*4^j))=512*((m+1)*4^(j+1)) by ring] at t
  exact t h
lemma fromZero (m i : ℕ) (h : ratio m i=0) (l : ℕ) :
    ratio m (i+2*l)=0 ∧ ratio m (i+2*l+1)=512 := by
  have step (j : ℕ) (hj : ratio m j=0) : ratio m (j+1)=512 := by
    have g:=jump m j (hj ▸ dvd_zero _)
    rwa [hj,sub_zero] at g
  induction l with
  | zero => exact ⟨h,step i h⟩
  | succ l ih =>
    have t:=jump m (i+2*l+1) (by rw [ih.2]; exact ⟨8,by decide⟩)
    rw [ih.2,sub_eq_iff_eq_add,show (512:R)+512=0 by decide] at t
    rw [show i+2*(l+1)=i+2*l+1+1 by omega]
    exact ⟨t,step _ t⟩
lemma choose (m : ℕ) : ∃ e : ℕ, e≤1 ∧ ∀ k, ratio m (e+2*k)≠0 := by
  by_cases h : ∀ k, ratio m (0+2*k)≠0
  · exact ⟨0,by decide,h⟩
  push Not at h
  obtain ⟨i,hi⟩:=h
  refine ⟨1,by decide,?_⟩
  intro k hk
  have ne : (0:R)≠512:=by decide
  rcases le_or_gt i k with l|l
  · have t:=(fromZero _ _ hi (k-i)).2
    rw [show 0+2*i+2*(k-i)+1=1+2*k by omega,hk] at t
    exact ne t
  · have t:=(fromZero _ _ hk (i-k-1)).2
    rw [show 1+2*k+2*(i-k-1)+1=0+2*i by omega,hi] at t
    exact ne t
lemma grid (x r : ℕ) (hx : 0<x) (h : Q 9 (512*x)≠0) :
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
end DiatomicAlternation

theorem stern_diatomic_alternating_nonzero_rays (m : ℕ) :
    ∃ e : ℕ, e≤1 ∧ ∀ k r : ℕ,
      (LUMoment.hankel (fun j => (sternDiatomic j:ℚ)) (2^(r+3))
        (2^(r+2)*(256*(m+1)*4^e*16^k-1)+1)).det ≠ 0 := by
  obtain ⟨e,he,h⟩:=DiatomicAlternation.choose m
  refine ⟨e,he,fun k r=>?_⟩
  rw [show 256*(m+1)*4^e*16^k=256*((m+1)*4^(e+2*k)) by
    rw [pow_add,pow_mul,show (4:ℕ)^2=16 by rfl]; ring]
  exact DiatomicAlternation.grid _ _ (by positivity) (h k)
