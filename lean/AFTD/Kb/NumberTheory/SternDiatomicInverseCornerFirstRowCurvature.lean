import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerThirdResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerResponseParities
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerSlope
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerUpperTestsZero
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerUpperTestsOne
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureWords
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthDifference
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation

/-!
# stern_diatomic_inverse_corner_first_row_curvature

Topic: elementary_number_theory   Node: 000701b4d4c7

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For every m and a≥8 take the second difference S of DiatomicBatch.corner 8 m from exponent a to a+4 with spacing two. Modulo 256 its upper left entry is sixteen times the lower right entry of the initial corner and its upper right entry is zero.
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Raised
open Jet
variable {d : Frame n}
set_option linter.unusedVariables false

open DiatomicAccel DiatomicBatch DiatomicRatioScale
local notation "res" => ZMod 512

lemma available (m a : ℕ) :
    ∃ d : Frame (order m (a+1)), Aligned d := by
  let k:=2^a*(m+1)-1
  have hk : k+1=2^a*(m+1):=Nat.sub_add_cancel (show 0<2^a*(m+1) by positivity)
  rw [show order m (a+1)=8*k+8 by
    unfold order;rw [pow_succ,show 8*k+8=8*(k+1) by ring,hk];ring]
  exact alignedFrame k
lemma ready (m a : ℕ) (ha : 4≤a) :
    ∃ d : Frame (order m a), Nonempty (Raised d) := by
  obtain ⟨p,rfl⟩:=Nat.exists_eq_add_of_le' (show 1≤a by omega)
  obtain ⟨d,hd⟩:=available m p
  exact ⟨d,raiseJet d hd⟩
lemma smallDrift (m a : ℕ) (ha : 6≤a) :
    DiatomicRatioScale.cut 8 7 (by decide) (drift m a)=128 := by
  have g (u : ℕ) : DiatomicRatioScale.cut 8 7 (by decide) (DiatomicBatch.corner 8 m u 1 1)=
      DiatomicBatch.corner 7 m u 1 1:=reduceVal m 1 1 0 u 8 7 (by decide)
  rw [drift,map_sub,g,g]
  exact stern_diatomic_inverse_corner_lower_slope m a ha
lemma annul (m a : ℕ) (ha : 6≤a) : (2:res)*drift m a=256 := by
  have q : (2:DiatomicRatioScale.A 8)^8 ∣ drift m a-128 := by
    apply recover (DiatomicRatioScale.cut 8 7 (by decide)) (by decide)
    rw [map_sub,smallDrift _ _ ha,map_ofNat,sub_self]
    exact dvd_zero _
  obtain ⟨x,hx⟩:=q
  change drift m a-128=(256:res)*x at hx
  rw [sub_eq_iff_eq_add.mp hx,mul_add,←mul_assoc,show (2:res)*256=0 by decide,zero_mul,zero_add]
  decide
lemma upper (m a : ℕ) (ha : 4≤a) :
    (2:res)*(bend m (a+4) 0 0-16*DiatomicBatch.corner 8 m (a+4) 1 1)=0 ∧
    (2:res)*bend m (a+4) 0 1=0 := by
  obtain ⟨d,⟨t⟩⟩:=ready m a ha
  obtain ⟨Ml,Mh,Mg,Mt⟩:=t.toJet.allMute (show 3≤a by omega)
  obtain ⟨e,f⟩ : (512:ℤ) ∣ t.totalA ∧ (512:ℤ) ∣ t.totalB := by
    cases h : d.α
    · exact stern_diatomic_inverse_corner_upper_tests_zero t Ml Mh Mg Mt h
    · exact stern_diatomic_inverse_corner_upper_tests_one t Ml Mh Mg Mt h
  have x:=(CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr e
  have y:=(CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr f
  rw [t.readA ha] at x
  rw [t.readB ha] at y
  have g:=(DiatomicCube.Scheme.unit9 d.odd).pow 2
  have p:=g.mul_right_eq_zero.mp x
  have q:=g.mul_right_eq_zero.mp y
  rw [mul_sub,mul_add,annul _ _ (by omega),annul _ _ (by omega),add_sub_cancel_right] at p
  have c : (2:res)*bend m (a+4) 1 1=0 := by
    change (2:res)*(drift m (a+4+2)-drift m (a+4))=0
    rw [mul_sub,annul _ _ (by omega),annul _ _ (by omega),sub_self]
  rw [mul_add,c,add_zero] at q
  exact ⟨p,q⟩
end Raised
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_first_row_curvature (m a : ℕ) (ha : 8≤a) :
    let C:=DiatomicBatch.corner 8 m
    let S:=fun i j => (C (a+4) i j-C (a+2) i j)-(C (a+2) i j-C a i j)
    (256:ZMod 512) ∣ S 0 0-16*C a 1 1 ∧ (256:ZMod 512) ∣ S 0 1 := by
  obtain ⟨p,rfl⟩:=Nat.exists_eq_add_of_le' (show 4≤a by omega)
  obtain ⟨h,k⟩:=DiatomicCube.Raised.upper m p (by omega)
  exact ⟨DiatomicSlots.erase (k:=8) (by decide) h,DiatomicSlots.erase (k:=8) (by decide) k⟩
