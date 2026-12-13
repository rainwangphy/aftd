import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_seven_height_band_certificate_group_04

Topic: combinatorics   Node: 3657f170f4f1

Provenance: helper lemma. OP-2872. Part of the width-seven certificate checked by the physical height-band transfer theorem.

The seven-height physical search accepts each displayed state with the stated remaining fuel. These states partition branches of the finite root check.
-/

namespace RecamanExcursionBand.Cert7
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn390 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n390 : Phys.check 7 49 sn390=true := by
  decide +kernel

def sn392 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n392 : Phys.check 7 48 sn392=true := by
  decide +kernel

def sn393 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n393 : Phys.check 7 48 sn393=true := by
  decide +kernel

def sn394 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n394 : Phys.check 7 48 sn394=true := by
  decide +kernel

def sn395 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n395 : Phys.check 7 48 sn395=true := by
  decide +kernel

def sn391 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n391 : Phys.check 7 49 sn391=true := by
  have ks : children sn391=[sn392,sn393,sn394,sn395] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n392,n393,n394,n395]

def sn389 : State := ⟨0,4,4,2,[⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n389 : Phys.check 7 50 sn389=true := by
  have ks : children sn389=[sn390,sn391] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n390,n391]

def sn397 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n397 : Phys.check 7 49 sn397=true := by
  decide +kernel

def sn398 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n398 : Phys.check 7 49 sn398=true := by
  decide +kernel

def sn399 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n399 : Phys.check 7 49 sn399=true := by
  decide +kernel

def sn400 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,5⟩],3⟩
theorem n400 : Phys.check 7 49 sn400=true := by
  decide +kernel

def sn396 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n396 : Phys.check 7 50 sn396=true := by
  have ks : children sn396=[sn397,sn398,sn399,sn400] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n397,n398,n399,n400]

def sn388 : State := ⟨0,4,4,1,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n388 : Phys.check 7 51 sn388=true := by
  have ks : children sn388=[sn389,sn396] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n389,n396]

def sn402 : State := ⟨0,6,5,0,[⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n402 : Phys.check 7 50 sn402=true := by
  decide +kernel

def sn404 : State := ⟨1,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n404 : Phys.check 7 49 sn404=true := by
  decide +kernel

def sn405 : State := ⟨3,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n405 : Phys.check 7 49 sn405=true := by
  decide +kernel

def sn407 : State := ⟨2,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n407 : Phys.check 7 48 sn407=true := by
  decide +kernel

def sn408 : State := ⟨4,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n408 : Phys.check 7 48 sn408=true := by
  decide +kernel

def sn406 : State := ⟨3,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n406 : Phys.check 7 49 sn406=true := by
  have ks : children sn406=[sn407,sn408] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n407,n408]

def sn403 : State := ⟨2,6,5,0,[⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n403 : Phys.check 7 50 sn403=true := by
  have ks : children sn403=[sn404,sn405,sn406] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n404,n405,n406]

def sn401 : State := ⟨1,5,4,0,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n401 : Phys.check 7 51 sn401=true := by
  have ks : children sn401=[sn402,sn403] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n402,n403]

def sn387 : State := ⟨0,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n387 : Phys.check 7 52 sn387=true := by
  have ks : children sn387=[sn388,sn401] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n388,n401]

def sn412 : State := ⟨0,6,7,1,[⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n412 : Phys.check 7 49 sn412=true := by
  decide +kernel

def sn413 : State := ⟨1,7,7,0,[⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n413 : Phys.check 7 49 sn413=true := by
  decide +kernel

def sn411 : State := ⟨0,6,7,0,[⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n411 : Phys.check 7 50 sn411=true := by
  have ks : children sn411=[sn412,sn413] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n412,n413]

def sn414 : State := ⟨2,6,7,0,[⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n414 : Phys.check 7 50 sn414=true := by
  decide +kernel

def sn410 : State := ⟨1,5,6,0,[⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n410 : Phys.check 7 51 sn410=true := by
  have ks : children sn410=[sn411,sn414] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n411,n414]

def sn416 : State := ⟨2,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n416 : Phys.check 7 50 sn416=true := by
  decide +kernel

def sn417 : State := ⟨4,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n417 : Phys.check 7 50 sn417=true := by
  decide +kernel

def sn418 : State := ⟨4,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n418 : Phys.check 7 50 sn418=true := by
  decide +kernel

def sn415 : State := ⟨3,5,6,0,[⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n415 : Phys.check 7 51 sn415=true := by
  have ks : children sn415=[sn416,sn417,sn418] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n416,n417,n418]

def sn409 : State := ⟨2,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n409 : Phys.check 7 52 sn409=true := by
  have ks : children sn409=[sn410,sn415] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n410,n415]

def sn386 : State := ⟨1,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n386 : Phys.check 7 53 sn386=true := by
  have ks : children sn386=[sn387,sn409] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n387,n409]

def sn423 : State := ⟨0,6,9,1,[⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n423 : Phys.check 7 49 sn423=true := by
  decide +kernel

def sn424 : State := ⟨1,7,9,0,[⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n424 : Phys.check 7 49 sn424=true := by
  decide +kernel

def sn422 : State := ⟨0,6,9,0,[⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n422 : Phys.check 7 50 sn422=true := by
  have ks : children sn422=[sn423,sn424] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n423,n424]

def sn425 : State := ⟨2,6,9,0,[⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n425 : Phys.check 7 50 sn425=true := by
  decide +kernel

def sn421 : State := ⟨1,5,8,0,[⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n421 : Phys.check 7 51 sn421=true := by
  have ks : children sn421=[sn422,sn425] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n422,n425]

def sn426 : State := ⟨3,5,8,0,[⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n426 : Phys.check 7 51 sn426=true := by
  decide +kernel

def sn420 : State := ⟨2,4,6,0,[⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n420 : Phys.check 7 52 sn420=true := by
  have ks : children sn420=[sn421,sn426] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n421,n426]

def sn427 : State := ⟨4,4,6,0,[⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n427 : Phys.check 7 52 sn427=true := by
  decide +kernel

def sn419 : State := ⟨3,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n419 : Phys.check 7 53 sn419=true := by
  have ks : children sn419=[sn420,sn427] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n420,n427]

def sn385 : State := ⟨2,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n385 : Phys.check 7 54 sn385=true := by
  have ks : children sn385=[sn386,sn419] := rfl
  apply Phys.branchCertificate (f:=53) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n386,n419]

end RecamanExcursionBand.Cert7

theorem recaman_seven_height_band_certificate_group_04 :
    RecamanExcursionBand.Phys.check 7 54 (⟨2,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩ : RecamanExcursionBand.State) = true := by
  exact RecamanExcursionBand.Cert7.n385
