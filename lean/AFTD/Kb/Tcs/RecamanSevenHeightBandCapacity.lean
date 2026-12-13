import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity
import AFTD.Kb.Tcs.RecamanSixHeightBandCapacity
import AFTD.Kb.Tcs.RecamanSevenHeightBandCertificateGroup01
import AFTD.Kb.Tcs.RecamanSevenHeightBandCertificateGroup02
import AFTD.Kb.Tcs.RecamanSevenHeightBandCertificateGroup03
import AFTD.Kb.Tcs.RecamanSevenHeightBandCertificateGroup04

/-!
# recaman_seven_height_band_capacity

Topic: combinatorics   Node: d064ab72fca0

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. AFTD height-band route to the witness–descent problem.

In any finite integer sign walk and any translate of 7 consecutive departure heights, the witnessed rises on those levels are at most the descents on those levels and their two immediate neighboring levels.
-/

namespace RecamanExcursionBand.Cert7
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn95 : State := ⟨1,1,0,1,[⟨0,1,0⟩,⟨0,0,0⟩],[],1⟩
theorem n95 : Phys.check 7 54 sn95=true := by
  have ks : children sn95=[sn96,sn146,sn197] := rfl
  apply Phys.branchCertificate (f:=53) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n96,n146,n197]

def sn1 : State := ⟨0,0,0,1,[⟨0,0,0⟩],[],1⟩
theorem n1 : Phys.check 7 55 sn1=true := by
  have ks : children sn1=[sn2,sn95] := rfl
  apply Phys.branchCertificate (f:=54) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2,n95]

def sn268 : State := ⟨1,1,0,0,[⟨0,0,0⟩],[],0⟩
theorem n268 : Phys.check 7 55 sn268=true := by
  have ks : children sn268=[sn269,sn385] := rfl
  apply Phys.branchCertificate (f:=54) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n269,n385]

def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 7 56 sn0=true := by
  have ks : children sn0=[sn1,sn268] := rfl
  apply Phys.branchCertificate (f:=55) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n1,n268]

end RecamanExcursionBand.Cert7

namespace RecamanExcursionBand.Phys
theorem rootsThrough7 (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 7) : Safe j {} := by
  by_cases low : j ≤ 6
  · exact rootsThrough6 j lo low
  · have eq : j=7 := by omega
    subst j
    exact ⟨_,RecamanExcursionBand.Cert7.n0⟩
end RecamanExcursionBand.Phys

theorem recaman_seven_height_band_capacity (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) (b : Int) :
    ((finite_walk_witnessed_up_steps u).filter (fun t => b+1 ≤ u t.castSucc ∧ u t.castSucc ≤ b+7)).card ≤
    ((finite_walk_down_steps u).filter (fun t => b ≤ u t.castSucc ∧ u t.castSucc ≤ b+8)).card := by
  simpa only [show ((7:Nat):Int) = (7:Int) from rfl, show b+(7:Int)+1=b+8 by omega] using
    (recaman_height_band_certificate_implies_capacity 7 (by decide) RecamanExcursionBand.Phys.rootsThrough7 N u hu b)
