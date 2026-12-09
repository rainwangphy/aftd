import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_04

Topic: combinatorics   Node: c45bd14a1dee

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, floor excursion, ordinary rise, ordinary rise, descent / floor excursion, floor excursion, ordinary rise, ordinary rise, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn485 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n485 : Phys.check 8 72 sn485=true := by
  decide +kernel

def sn487 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n487 : Phys.check 8 71 sn487=true := by
  decide +kernel

def sn488 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n488 : Phys.check 8 71 sn488=true := by
  decide +kernel

def sn491 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n491 : Phys.check 8 69 sn491=true := by
  decide +kernel

def sn492 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n492 : Phys.check 8 69 sn492=true := by
  decide +kernel

def sn493 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n493 : Phys.check 8 69 sn493=true := by
  decide +kernel

def sn494 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n494 : Phys.check 8 69 sn494=true := by
  decide +kernel

def sn490 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n490 : Phys.check 8 70 sn490=true := by
  have ks : children sn490=[sn491,sn492,sn493,sn494] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n491,n492,n493,n494]

def sn495 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n495 : Phys.check 8 70 sn495=true := by
  decide +kernel

def sn489 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n489 : Phys.check 8 71 sn489=true := by
  have ks : children sn489=[sn490,sn495] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n490,n495]

def sn496 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,5⟩],5⟩
theorem n496 : Phys.check 8 71 sn496=true := by
  decide +kernel

def sn497 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩],5⟩
theorem n497 : Phys.check 8 71 sn497=true := by
  decide +kernel

def sn498 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩],5⟩
theorem n498 : Phys.check 8 71 sn498=true := by
  decide +kernel

def sn486 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n486 : Phys.check 8 72 sn486=true := by
  have ks : children sn486=[sn487,sn488,sn489,sn496,sn497,sn498] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n487,n488,n489,n496,n497,n498]

def sn484 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n484 : Phys.check 8 73 sn484=true := by
  have ks : children sn484=[sn485,sn486] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n485,n486]

def sn500 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n500 : Phys.check 8 72 sn500=true := by
  decide +kernel

def sn502 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n502 : Phys.check 8 71 sn502=true := by
  decide +kernel

def sn503 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n503 : Phys.check 8 71 sn503=true := by
  decide +kernel

def sn506 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n506 : Phys.check 8 69 sn506=true := by
  decide +kernel

def sn507 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n507 : Phys.check 8 69 sn507=true := by
  decide +kernel

def sn505 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n505 : Phys.check 8 70 sn505=true := by
  have ks : children sn505=[sn506,sn507] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n506,n507]

def sn508 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n508 : Phys.check 8 70 sn508=true := by
  decide +kernel

def sn504 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n504 : Phys.check 8 71 sn504=true := by
  have ks : children sn504=[sn505,sn508] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n505,n508]

def sn501 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n501 : Phys.check 8 72 sn501=true := by
  have ks : children sn501=[sn502,sn503,sn504] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n502,n503,n504]

def sn509 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩],4⟩
theorem n509 : Phys.check 8 72 sn509=true := by
  decide +kernel

def sn511 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n511 : Phys.check 8 71 sn511=true := by
  decide +kernel

def sn512 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n512 : Phys.check 8 71 sn512=true := by
  decide +kernel

def sn515 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n515 : Phys.check 8 69 sn515=true := by
  decide +kernel

def sn516 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n516 : Phys.check 8 69 sn516=true := by
  decide +kernel

def sn514 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n514 : Phys.check 8 70 sn514=true := by
  have ks : children sn514=[sn515,sn516] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n515,n516]

def sn517 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n517 : Phys.check 8 70 sn517=true := by
  decide +kernel

def sn513 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n513 : Phys.check 8 71 sn513=true := by
  have ks : children sn513=[sn514,sn517] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n514,n517]

def sn510 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n510 : Phys.check 8 72 sn510=true := by
  have ks : children sn510=[sn511,sn512,sn513] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n511,n512,n513]

def sn499 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n499 : Phys.check 8 73 sn499=true := by
  have ks : children sn499=[sn500,sn501,sn509,sn510] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n500,n501,n509,n510]

def sn483 : State := ⟨0,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n483 : Phys.check 8 74 sn483=true := by
  have ks : children sn483=[sn484,sn499] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n484,n499]

def sn521 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n521 : Phys.check 8 71 sn521=true := by
  decide +kernel

def sn522 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n522 : Phys.check 8 71 sn522=true := by
  decide +kernel

def sn520 : State := ⟨0,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n520 : Phys.check 8 72 sn520=true := by
  have ks : children sn520=[sn521,sn522] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n521,n522]

def sn524 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n524 : Phys.check 8 71 sn524=true := by
  decide +kernel

def sn525 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n525 : Phys.check 8 71 sn525=true := by
  decide +kernel

def sn523 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n523 : Phys.check 8 72 sn523=true := by
  have ks : children sn523=[sn524,sn525] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n524,n525]

def sn529 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],6⟩
theorem n529 : Phys.check 8 69 sn529=true := by
  decide +kernel

def sn530 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n530 : Phys.check 8 69 sn530=true := by
  decide +kernel

def sn528 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n528 : Phys.check 8 70 sn528=true := by
  have ks : children sn528=[sn529,sn530] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n529,n530]

def sn531 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n531 : Phys.check 8 70 sn531=true := by
  decide +kernel

def sn532 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩,⟨0,1,2,7⟩],4⟩
theorem n532 : Phys.check 8 70 sn532=true := by
  decide +kernel

def sn527 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],4⟩
theorem n527 : Phys.check 8 71 sn527=true := by
  have ks : children sn527=[sn528,sn531,sn532] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n528,n531,n532]

def sn534 : State := ⟨2,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n534 : Phys.check 8 70 sn534=true := by
  decide +kernel

def sn535 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],6⟩
theorem n535 : Phys.check 8 70 sn535=true := by
  decide +kernel

def sn536 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n536 : Phys.check 8 70 sn536=true := by
  decide +kernel

def sn533 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],5⟩
theorem n533 : Phys.check 8 71 sn533=true := by
  have ks : children sn533=[sn534,sn535,sn536] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n534,n535,n536]

def sn526 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,7⟩],4⟩
theorem n526 : Phys.check 8 72 sn526=true := by
  have ks : children sn526=[sn527,sn533] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n527,n533]

def sn537 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩],4⟩
theorem n537 : Phys.check 8 72 sn537=true := by
  decide +kernel

def sn519 : State := ⟨1,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n519 : Phys.check 8 73 sn519=true := by
  have ks : children sn519=[sn520,sn523,sn526,sn537] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n520,n523,n526,n537]

def sn539 : State := ⟨2,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n539 : Phys.check 8 72 sn539=true := by
  decide +kernel

def sn540 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n540 : Phys.check 8 72 sn540=true := by
  decide +kernel

def sn545 : State := ⟨0,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n545 : Phys.check 8 68 sn545=true := by
  decide +kernel

def sn546 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n546 : Phys.check 8 68 sn546=true := by
  decide +kernel

def sn547 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,19⟩],5⟩
theorem n547 : Phys.check 8 68 sn547=true := by
  decide +kernel

def sn548 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩],5⟩
theorem n548 : Phys.check 8 68 sn548=true := by
  decide +kernel

def sn544 : State := ⟨1,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n544 : Phys.check 8 69 sn544=true := by
  have ks : children sn544=[sn545,sn546,sn547,sn548] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n545,n546,n547,n548]

def sn549 : State := ⟨3,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n549 : Phys.check 8 69 sn549=true := by
  decide +kernel

def sn543 : State := ⟨2,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n543 : Phys.check 8 70 sn543=true := by
  have ks : children sn543=[sn544,sn549] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n544,n549]

def sn550 : State := ⟨4,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n550 : Phys.check 8 70 sn550=true := by
  decide +kernel

def sn542 : State := ⟨3,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n542 : Phys.check 8 71 sn542=true := by
  have ks : children sn542=[sn543,sn550] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n543,n550]

def sn551 : State := ⟨5,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n551 : Phys.check 8 71 sn551=true := by
  decide +kernel

def sn541 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n541 : Phys.check 8 72 sn541=true := by
  have ks : children sn541=[sn542,sn551] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n542,n551]

def sn538 : State := ⟨3,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n538 : Phys.check 8 73 sn538=true := by
  have ks : children sn538=[sn539,sn540,sn541] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n539,n540,n541]

def sn518 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n518 : Phys.check 8 74 sn518=true := by
  have ks : children sn518=[sn519,sn538] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n519,n538]

def sn556 : State := ⟨0,6,7,4,[⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n556 : Phys.check 8 70 sn556=true := by
  decide +kernel

def sn558 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n558 : Phys.check 8 69 sn558=true := by
  decide +kernel

def sn559 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n559 : Phys.check 8 69 sn559=true := by
  decide +kernel

def sn560 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,4⟩],5⟩
theorem n560 : Phys.check 8 69 sn560=true := by
  decide +kernel

def sn561 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n561 : Phys.check 8 69 sn561=true := by
  decide +kernel

def sn564 : State := ⟨0,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,4⟩],6⟩
theorem n564 : Phys.check 8 67 sn564=true := by
  decide +kernel

def sn565 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,4⟩],6⟩
theorem n565 : Phys.check 8 67 sn565=true := by
  decide +kernel

def sn566 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩,⟨0,1,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n566 : Phys.check 8 67 sn566=true := by
  decide +kernel

def sn567 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,11⟩,⟨0,1,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n567 : Phys.check 8 67 sn567=true := by
  decide +kernel

def sn563 : State := ⟨1,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n563 : Phys.check 8 68 sn563=true := by
  have ks : children sn563=[sn564,sn565,sn566,sn567] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n564,n565,n566,n567]

def sn568 : State := ⟨3,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,4⟩],6⟩
theorem n568 : Phys.check 8 68 sn568=true := by
  decide +kernel

def sn562 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n562 : Phys.check 8 69 sn562=true := by
  have ks : children sn562=[sn563,sn568] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n563,n568]

def sn569 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,1,2,4⟩],5⟩
theorem n569 : Phys.check 8 69 sn569=true := by
  decide +kernel

def sn557 : State := ⟨1,7,7,3,[⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n557 : Phys.check 8 70 sn557=true := by
  have ks : children sn557=[sn558,sn559,sn560,sn561,sn562,sn569] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n558,n559,n560,n561,n562,n569]

def sn555 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n555 : Phys.check 8 71 sn555=true := by
  have ks : children sn555=[sn556,sn557] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n556,n557]

def sn571 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n571 : Phys.check 8 70 sn571=true := by
  decide +kernel

def sn573 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n573 : Phys.check 8 69 sn573=true := by
  decide +kernel

def sn574 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n574 : Phys.check 8 69 sn574=true := by
  decide +kernel

def sn575 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n575 : Phys.check 8 69 sn575=true := by
  decide +kernel

def sn572 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n572 : Phys.check 8 70 sn572=true := by
  have ks : children sn572=[sn573,sn574,sn575] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n573,n574,n575]

def sn577 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],4⟩
theorem n577 : Phys.check 8 69 sn577=true := by
  decide +kernel

def sn578 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],5⟩
theorem n578 : Phys.check 8 69 sn578=true := by
  decide +kernel

def sn581 : State := ⟨1,11,15,2,[⟨2,2,(-7)⟩,⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],4⟩
theorem n581 : Phys.check 8 67 sn581=true := by
  decide +kernel

def sn582 : State := ⟨3,11,15,2,[⟨2,2,(-7)⟩,⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],5⟩
theorem n582 : Phys.check 8 67 sn582=true := by
  decide +kernel

def sn580 : State := ⟨2,10,13,2,[⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],4⟩
theorem n580 : Phys.check 8 68 sn580=true := by
  have ks : children sn580=[sn581,sn582] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n581,n582]

def sn583 : State := ⟨4,10,13,2,[⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],5⟩
theorem n583 : Phys.check 8 68 sn583=true := by
  decide +kernel

def sn579 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],4⟩
theorem n579 : Phys.check 8 69 sn579=true := by
  have ks : children sn579=[sn580,sn583] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n580,n583]

def sn576 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,4⟩],4⟩
theorem n576 : Phys.check 8 70 sn576=true := by
  have ks : children sn576=[sn577,sn578,sn579] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n577,n578,n579]

def sn570 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n570 : Phys.check 8 71 sn570=true := by
  have ks : children sn570=[sn571,sn572,sn576] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n571,n572,n576]

def sn554 : State := ⟨0,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n554 : Phys.check 8 72 sn554=true := by
  have ks : children sn554=[sn555,sn570] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n555,n570]

def sn587 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n587 : Phys.check 8 69 sn587=true := by
  decide +kernel

def sn588 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n588 : Phys.check 8 69 sn588=true := by
  decide +kernel

def sn586 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n586 : Phys.check 8 70 sn586=true := by
  have ks : children sn586=[sn587,sn588] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n587,n588]

def sn589 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n589 : Phys.check 8 70 sn589=true := by
  decide +kernel

def sn590 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩,⟨0,1,2,4⟩],4⟩
theorem n590 : Phys.check 8 70 sn590=true := by
  decide +kernel

def sn585 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n585 : Phys.check 8 71 sn585=true := by
  have ks : children sn585=[sn586,sn589,sn590] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n586,n589,n590]

def sn592 : State := ⟨2,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n592 : Phys.check 8 70 sn592=true := by
  decide +kernel

def sn593 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n593 : Phys.check 8 70 sn593=true := by
  decide +kernel

def sn594 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n594 : Phys.check 8 70 sn594=true := by
  decide +kernel

def sn591 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n591 : Phys.check 8 71 sn591=true := by
  have ks : children sn591=[sn592,sn593,sn594] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n592,n593,n594]

def sn584 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n584 : Phys.check 8 72 sn584=true := by
  have ks : children sn584=[sn585,sn591] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n585,n591]

def sn595 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩,⟨0,1,2,4⟩],3⟩
theorem n595 : Phys.check 8 72 sn595=true := by
  decide +kernel

def sn553 : State := ⟨1,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],3⟩
theorem n553 : Phys.check 8 73 sn553=true := by
  have ks : children sn553=[sn554,sn584,sn595] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n554,n584,n595]

def sn600 : State := ⟨0,8,12,3,[⟨0,2,12⟩,⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n600 : Phys.check 8 69 sn600=true := by
  decide +kernel

def sn601 : State := ⟨1,9,12,2,[⟨0,2,12⟩,⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n601 : Phys.check 8 69 sn601=true := by
  decide +kernel

def sn599 : State := ⟨0,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n599 : Phys.check 8 70 sn599=true := by
  have ks : children sn599=[sn600,sn601] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n600,n601]

def sn602 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n602 : Phys.check 8 70 sn602=true := by
  decide +kernel

def sn603 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,12⟩,⟨0,1,2,4⟩],4⟩
theorem n603 : Phys.check 8 70 sn603=true := by
  decide +kernel

def sn598 : State := ⟨1,7,11,2,[⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n598 : Phys.check 8 71 sn598=true := by
  have ks : children sn598=[sn599,sn602,sn603] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n599,n602,n603]

def sn604 : State := ⟨3,7,11,2,[⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n604 : Phys.check 8 71 sn604=true := by
  decide +kernel

def sn597 : State := ⟨2,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n597 : Phys.check 8 72 sn597=true := by
  have ks : children sn597=[sn598,sn604] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n598,n604]

def sn605 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n605 : Phys.check 8 72 sn605=true := by
  decide +kernel

def sn611 : State := ⟨0,10,19,3,[⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n611 : Phys.check 8 67 sn611=true := by
  decide +kernel

def sn613 : State := ⟨0,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n613 : Phys.check 8 66 sn613=true := by
  decide +kernel

def sn614 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],6⟩
theorem n614 : Phys.check 8 66 sn614=true := by
  decide +kernel

def sn615 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,20⟩,⟨0,1,2,4⟩],5⟩
theorem n615 : Phys.check 8 66 sn615=true := by
  decide +kernel

def sn612 : State := ⟨1,11,19,2,[⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n612 : Phys.check 8 67 sn612=true := by
  have ks : children sn612=[sn613,sn614,sn615] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n613,n614,n615]

def sn610 : State := ⟨0,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n610 : Phys.check 8 68 sn610=true := by
  have ks : children sn610=[sn611,sn612] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n611,n612]

def sn616 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n616 : Phys.check 8 68 sn616=true := by
  decide +kernel

def sn618 : State := ⟨1,11,21,2,[⟨2,2,(-1)⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,4⟩],4⟩
theorem n618 : Phys.check 8 67 sn618=true := by
  decide +kernel

def sn619 : State := ⟨3,11,21,2,[⟨2,2,(-1)⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,4⟩],5⟩
theorem n619 : Phys.check 8 67 sn619=true := by
  decide +kernel

def sn617 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,4⟩],4⟩
theorem n617 : Phys.check 8 68 sn617=true := by
  have ks : children sn617=[sn618,sn619] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n618,n619]

def sn609 : State := ⟨1,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n609 : Phys.check 8 69 sn609=true := by
  have ks : children sn609=[sn610,sn616,sn617] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n610,n616,n617]

def sn620 : State := ⟨3,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n620 : Phys.check 8 69 sn620=true := by
  decide +kernel

def sn608 : State := ⟨2,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n608 : Phys.check 8 70 sn608=true := by
  have ks : children sn608=[sn609,sn620] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n609,n620]

def sn621 : State := ⟨4,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n621 : Phys.check 8 70 sn621=true := by
  decide +kernel

def sn607 : State := ⟨3,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n607 : Phys.check 8 71 sn607=true := by
  have ks : children sn607=[sn608,sn621] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n608,n621]

def sn622 : State := ⟨5,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n622 : Phys.check 8 71 sn622=true := by
  decide +kernel

def sn606 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n606 : Phys.check 8 72 sn606=true := by
  have ks : children sn606=[sn607,sn622] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n607,n622]

def sn596 : State := ⟨3,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n596 : Phys.check 8 73 sn596=true := by
  have ks : children sn596=[sn597,sn605,sn606] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n597,n605,n606]

def sn552 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],3⟩
theorem n552 : Phys.check 8 74 sn552=true := by
  have ks : children sn552=[sn553,sn596] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n553,n596]

def sn623 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩],3⟩
theorem n623 : Phys.check 8 74 sn623=true := by
  decide +kernel

def sn482 : State := ⟨1,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n482 : Phys.check 8 75 sn482=true := by
  have ks : children sn482=[sn483,sn518,sn552,sn623] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n483,n518,n552,n623]

def sn628 : State := ⟨0,6,9,3,[⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n628 : Phys.check 8 71 sn628=true := by
  decide +kernel

def sn630 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n630 : Phys.check 8 70 sn630=true := by
  decide +kernel

def sn631 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n631 : Phys.check 8 70 sn631=true := by
  decide +kernel

def sn632 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n632 : Phys.check 8 70 sn632=true := by
  decide +kernel

def sn633 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩],5⟩
theorem n633 : Phys.check 8 70 sn633=true := by
  decide +kernel

def sn629 : State := ⟨1,7,9,2,[⟨0,2,9⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n629 : Phys.check 8 71 sn629=true := by
  have ks : children sn629=[sn630,sn631,sn632,sn633] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n630,n631,n632,n633]

def sn627 : State := ⟨0,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n627 : Phys.check 8 72 sn627=true := by
  have ks : children sn627=[sn628,sn629] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n628,n629]

def sn635 : State := ⟨1,7,11,2,[⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n635 : Phys.check 8 71 sn635=true := by
  decide +kernel

def sn636 : State := ⟨3,7,11,2,[⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n636 : Phys.check 8 71 sn636=true := by
  decide +kernel

def sn634 : State := ⟨2,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n634 : Phys.check 8 72 sn634=true := by
  have ks : children sn634=[sn635,sn636] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n635,n636]

def sn639 : State := ⟨0,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],5⟩
theorem n639 : Phys.check 8 70 sn639=true := by
  decide +kernel

def sn640 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],5⟩
theorem n640 : Phys.check 8 70 sn640=true := by
  decide +kernel

def sn641 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,12⟩,⟨0,1,2,9⟩],4⟩
theorem n641 : Phys.check 8 70 sn641=true := by
  decide +kernel

def sn638 : State := ⟨1,7,11,2,[⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],4⟩
theorem n638 : Phys.check 8 71 sn638=true := by
  have ks : children sn638=[sn639,sn640,sn641] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n639,n640,n641]

def sn643 : State := ⟨2,8,14,2,[⟨3,2,(-10)⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],5⟩
theorem n643 : Phys.check 8 70 sn643=true := by
  decide +kernel

def sn644 : State := ⟨4,8,14,2,[⟨3,2,(-10)⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],6⟩
theorem n644 : Phys.check 8 70 sn644=true := by
  decide +kernel

def sn645 : State := ⟨4,8,14,2,[⟨3,2,(-10)⟩,⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],5⟩
theorem n645 : Phys.check 8 70 sn645=true := by
  decide +kernel

def sn642 : State := ⟨3,7,11,2,[⟨2,2,(-3)⟩,⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],5⟩
theorem n642 : Phys.check 8 71 sn642=true := by
  have ks : children sn642=[sn643,sn644,sn645] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n643,n644,n645]

def sn637 : State := ⟨2,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,9⟩],4⟩
theorem n637 : Phys.check 8 72 sn637=true := by
  have ks : children sn637=[sn638,sn642] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n638,n642]

def sn646 : State := ⟨2,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,9⟩],4⟩
theorem n646 : Phys.check 8 72 sn646=true := by
  decide +kernel

def sn626 : State := ⟨1,5,8,2,[⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n626 : Phys.check 8 73 sn626=true := by
  have ks : children sn626=[sn627,sn634,sn637,sn646] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n627,n634,n637,n646]

def sn648 : State := ⟨2,6,11,2,[⟨3,2,(-7)⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n648 : Phys.check 8 72 sn648=true := by
  decide +kernel

def sn649 : State := ⟨4,6,11,2,[⟨3,2,(-7)⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n649 : Phys.check 8 72 sn649=true := by
  decide +kernel

def sn647 : State := ⟨3,5,8,2,[⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n647 : Phys.check 8 73 sn647=true := by
  have ks : children sn647=[sn648,sn649] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n648,n649]

def sn625 : State := ⟨2,4,6,2,[⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n625 : Phys.check 8 74 sn625=true := by
  have ks : children sn625=[sn626,sn647] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n626,n647]

def sn653 : State := ⟨1,7,15,2,[⟨2,2,1⟩,⟨3,2,(-5)⟩,⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n653 : Phys.check 8 71 sn653=true := by
  decide +kernel

def sn654 : State := ⟨3,7,15,2,[⟨2,2,1⟩,⟨3,2,(-5)⟩,⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n654 : Phys.check 8 71 sn654=true := by
  decide +kernel

def sn652 : State := ⟨2,6,13,2,[⟨3,2,(-5)⟩,⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n652 : Phys.check 8 72 sn652=true := by
  have ks : children sn652=[sn653,sn654] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n653,n654]

def sn655 : State := ⟨4,6,13,2,[⟨3,2,(-5)⟩,⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n655 : Phys.check 8 72 sn655=true := by
  decide +kernel

def sn651 : State := ⟨3,5,10,2,[⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n651 : Phys.check 8 73 sn651=true := by
  have ks : children sn651=[sn652,sn655] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n652,n655]

def sn656 : State := ⟨5,5,10,2,[⟨4,2,(-10)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n656 : Phys.check 8 73 sn656=true := by
  decide +kernel

def sn650 : State := ⟨4,4,6,2,[⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n650 : Phys.check 8 74 sn650=true := by
  have ks : children sn650=[sn651,sn656] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n651,n656]

def sn624 : State := ⟨3,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n624 : Phys.check 8 75 sn624=true := by
  have ks : children sn624=[sn625,sn650] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n625,n650]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_04 :
    RecamanExcursionBand.Phys.check 8 75 (⟨1,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 75 (⟨3,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n482,RecamanExcursionBand.Cert8.n624⟩
