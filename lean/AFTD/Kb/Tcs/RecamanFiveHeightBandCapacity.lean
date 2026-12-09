import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_five_height_band_capacity

Topic: combinatorics   Node: 769835ff2efa

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, Sections 5, 7 and 9. The area witness comes from the finite sign walk problem. The height-band reduction and bounded-cost excursion calculation are original.

For every integer base height, all witnessed rises from the next five departure heights together are at most the descents from those heights plus one height on either side.
-/

namespace RecamanExcursionBand.Cert1
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 1 8 sn0=true := by
  decide +kernel

end RecamanExcursionBand.Cert1

namespace RecamanExcursionBand.Cert2
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 2 10 sn0=true := by
  decide +kernel

end RecamanExcursionBand.Cert2

namespace RecamanExcursionBand.Cert3
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 3 15 sn0=true := by
  decide +kernel

end RecamanExcursionBand.Cert3

namespace RecamanExcursionBand.Cert4
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 4 22 sn0=true := by
  decide +kernel

end RecamanExcursionBand.Cert4

namespace RecamanExcursionBand.Cert5
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn2 : State := ⟨0,0,0,2,[⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n2 : Phys.check 5 30 sn2=true := by
  decide +kernel

def sn3 : State := ⟨1,1,0,1,[⟨0,1,0⟩,⟨0,0,0⟩],[],1⟩
theorem n3 : Phys.check 5 30 sn3=true := by
  decide +kernel

def sn1 : State := ⟨0,0,0,1,[⟨0,0,0⟩],[],1⟩
theorem n1 : Phys.check 5 31 sn1=true := by
  have ks : children sn1=[sn2,sn3] := rfl
  apply Phys.branchCertificate (f:=30) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2,n3]

def sn4 : State := ⟨1,1,0,0,[⟨0,0,0⟩],[],0⟩
theorem n4 : Phys.check 5 31 sn4=true := by
  decide +kernel

def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 5 32 sn0=true := by
  have ks : children sn0=[sn1,sn4] := rfl
  apply Phys.branchCertificate (f:=31) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n1,n4]

end RecamanExcursionBand.Cert5
namespace RecamanExcursionBand.Phys
theorem rootsThrough5 (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 5) : Safe j {} := by
  interval_cases j
  · exact ⟨_,RecamanExcursionBand.Cert1.n0⟩
  · exact ⟨_,RecamanExcursionBand.Cert2.n0⟩
  · exact ⟨_,RecamanExcursionBand.Cert3.n0⟩
  · exact ⟨_,RecamanExcursionBand.Cert4.n0⟩
  · exact ⟨_,RecamanExcursionBand.Cert5.n0⟩
end RecamanExcursionBand.Phys

theorem recaman_five_height_band_capacity (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) (b : Int) :
    ((finite_walk_witnessed_up_steps u).filter (fun t => b+1≤u t.castSucc ∧ u t.castSucc≤b+5)).card ≤
    ((finite_walk_down_steps u).filter (fun t => b≤u t.castSucc ∧ u t.castSucc≤b+6)).card := by
  simpa only [show ((5:Nat):Int) = (5:Int) from rfl, show b+(5:Int)+1=b+6 by omega] using (recaman_height_band_certificate_implies_capacity 5 (by decide) RecamanExcursionBand.Phys.rootsThrough5 N u hu b)
