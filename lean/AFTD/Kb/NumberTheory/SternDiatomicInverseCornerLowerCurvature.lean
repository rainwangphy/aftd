import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerThirdResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureWords
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRowCurvature
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureBranch00
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureBranch01
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureBranch10
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureBranch11
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation

/-!
# stern_diatomic_inverse_corner_lower_curvature

Topic: elementary_number_theory   Node: 5565ce04b363

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For all m and a≥8 the lower diagonal entry of DiatomicBatch.corner 8 m at exponents a, a+2 and a+4 has zero second difference modulo 512.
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

lemma lower (m a : ℕ) (ha : 4≤a) : bend m (a+4) 1 1=0 := by
  obtain ⟨d,⟨t⟩⟩:=ready m a ha
  obtain ⟨Ml,Mh,Mg,Mt⟩:=t.toJet.allMute (show 3≤a by omega)
  obtain ⟨v⟩:=thirds t Ml Mh Mg Mt
  have q : (512:ℤ) ∣ totalC v := by
    obtain ⟨i,j,hM⟩:=t.toJet.wavePair
    cases h : d.α <;> rcases (show (2:ℤ) ∣ i-0 ∨ (2:ℤ) ∣ i-1 by omega) with hi|hi
    · exact stern_diatomic_inverse_corner_curvature_branch_00 ha t v h i j hM hi
    · exact stern_diatomic_inverse_corner_curvature_branch_01 ha t v h i j hM hi
    · exact stern_diatomic_inverse_corner_curvature_branch_10 ha t v h i j hM hi
    · exact stern_diatomic_inverse_corner_curvature_branch_11 ha t v h i j hM hi
  have e:=(CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr q
  rw [readC ha] at e
  exact ((DiatomicCube.Scheme.unit9 d.odd).pow 2).mul_right_eq_zero.mp e
end Raised
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_lower_curvature (m a : ℕ) (ha : 8≤a) :
    let C:=DiatomicBatch.corner 8 m
    (C (a+4) 1 1-C (a+2) 1 1)-(C (a+2) 1 1-C a 1 1)=0 := by
  obtain ⟨p,rfl⟩:=Nat.exists_eq_add_of_le' (show 4≤a by omega)
  exact DiatomicCube.Raised.lower m p (by omega)
