import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_06

Topic: combinatorics   Node: 6ae5653e5830

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, floor excursion, ordinary rise, credited rise, descent, descent, ordinary rise / floor excursion, floor excursion, ordinary rise, credited rise, descent, ordinary rise / floor excursion, floor excursion, ordinary rise, credited rise, descent, credited rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn781 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n781 : Phys.check 8 70 sn781=true := by
  decide +kernel

def sn783 : State := ⟨0,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n783 : Phys.check 8 69 sn783=true := by
  decide +kernel

def sn784 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n784 : Phys.check 8 69 sn784=true := by
  decide +kernel

def sn785 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],5⟩
theorem n785 : Phys.check 8 69 sn785=true := by
  decide +kernel

def sn786 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩,⟨0,1,2,1⟩],5⟩
theorem n786 : Phys.check 8 69 sn786=true := by
  decide +kernel

def sn787 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,6⟩,⟨0,1,2,1⟩],5⟩
theorem n787 : Phys.check 8 69 sn787=true := by
  decide +kernel

def sn788 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,6⟩,⟨0,1,2,1⟩],5⟩
theorem n788 : Phys.check 8 69 sn788=true := by
  decide +kernel

def sn789 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,6⟩,⟨0,1,2,1⟩],5⟩
theorem n789 : Phys.check 8 69 sn789=true := by
  decide +kernel

def sn782 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n782 : Phys.check 8 70 sn782=true := by
  have ks : children sn782=[sn783,sn784,sn785,sn786,sn787,sn788,sn789] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n783,n784,n785,n786,n787,n788,n789]

def sn780 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n780 : Phys.check 8 71 sn780=true := by
  have ks : children sn780=[sn781,sn782] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n781,n782]

def sn791 : State := ⟨0,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n791 : Phys.check 8 70 sn791=true := by
  decide +kernel

def sn792 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n792 : Phys.check 8 70 sn792=true := by
  decide +kernel

def sn793 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,6⟩,⟨0,1,2,1⟩],4⟩
theorem n793 : Phys.check 8 70 sn793=true := by
  decide +kernel

def sn790 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n790 : Phys.check 8 71 sn790=true := by
  have ks : children sn790=[sn791,sn792,sn793] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n791,n792,n793]

def sn779 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n779 : Phys.check 8 72 sn779=true := by
  have ks : children sn779=[sn780,sn790] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n780,n790]

def sn796 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n796 : Phys.check 8 70 sn796=true := by
  decide +kernel

def sn797 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n797 : Phys.check 8 70 sn797=true := by
  decide +kernel

def sn799 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n799 : Phys.check 8 69 sn799=true := by
  decide +kernel

def sn800 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n800 : Phys.check 8 69 sn800=true := by
  decide +kernel

def sn798 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n798 : Phys.check 8 70 sn798=true := by
  have ks : children sn798=[sn799,sn800] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n799,n800]

def sn795 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n795 : Phys.check 8 71 sn795=true := by
  have ks : children sn795=[sn796,sn797,sn798] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n796,n797,n798]

def sn801 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n801 : Phys.check 8 71 sn801=true := by
  decide +kernel

def sn806 : State := ⟨0,10,13,3,[⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n806 : Phys.check 8 67 sn806=true := by
  decide +kernel

def sn807 : State := ⟨1,11,13,2,[⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n807 : Phys.check 8 67 sn807=true := by
  decide +kernel

def sn805 : State := ⟨0,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n805 : Phys.check 8 68 sn805=true := by
  have ks : children sn805=[sn806,sn807] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n806,n807]

def sn808 : State := ⟨2,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n808 : Phys.check 8 68 sn808=true := by
  decide +kernel

def sn810 : State := ⟨1,11,15,2,[⟨2,2,(-7)⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,13⟩,⟨0,1,2,1⟩],4⟩
theorem n810 : Phys.check 8 67 sn810=true := by
  decide +kernel

def sn811 : State := ⟨3,11,15,2,[⟨2,2,(-7)⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,13⟩,⟨0,1,2,1⟩],5⟩
theorem n811 : Phys.check 8 67 sn811=true := by
  decide +kernel

def sn809 : State := ⟨2,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,13⟩,⟨0,1,2,1⟩],4⟩
theorem n809 : Phys.check 8 68 sn809=true := by
  have ks : children sn809=[sn810,sn811] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n810,n811]

def sn804 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n804 : Phys.check 8 69 sn804=true := by
  have ks : children sn804=[sn805,sn808,sn809] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n805,n808,n809]

def sn812 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n812 : Phys.check 8 69 sn812=true := by
  decide +kernel

def sn803 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n803 : Phys.check 8 70 sn803=true := by
  have ks : children sn803=[sn804,sn812] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n804,n812]

def sn815 : State := ⟨2,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n815 : Phys.check 8 68 sn815=true := by
  decide +kernel

def sn816 : State := ⟨4,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n816 : Phys.check 8 68 sn816=true := by
  decide +kernel

def sn817 : State := ⟨4,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n817 : Phys.check 8 68 sn817=true := by
  decide +kernel

def sn814 : State := ⟨3,9,14,2,[⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n814 : Phys.check 8 69 sn814=true := by
  have ks : children sn814=[sn815,sn816,sn817] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n815,n816,n817]

def sn818 : State := ⟨5,9,14,2,[⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n818 : Phys.check 8 69 sn818=true := by
  decide +kernel

def sn813 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n813 : Phys.check 8 70 sn813=true := by
  have ks : children sn813=[sn814,sn818] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n814,n818]

def sn802 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n802 : Phys.check 8 71 sn802=true := by
  have ks : children sn802=[sn803,sn813] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n803,n813]

def sn794 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n794 : Phys.check 8 72 sn794=true := by
  have ks : children sn794=[sn795,sn801,sn802] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n795,n801,n802]

def sn823 : State := ⟨0,8,8,4,[⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n823 : Phys.check 8 68 sn823=true := by
  decide +kernel

def sn825 : State := ⟨0,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n825 : Phys.check 8 67 sn825=true := by
  decide +kernel

def sn826 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n826 : Phys.check 8 67 sn826=true := by
  decide +kernel

def sn827 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n827 : Phys.check 8 67 sn827=true := by
  decide +kernel

def sn828 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,5⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n828 : Phys.check 8 67 sn828=true := by
  decide +kernel

def sn829 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,9⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n829 : Phys.check 8 67 sn829=true := by
  decide +kernel

def sn830 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,9⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n830 : Phys.check 8 67 sn830=true := by
  decide +kernel

def sn831 : State := ⟨2,10,9,3,[⟨1,3,(-1)⟩,⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n831 : Phys.check 8 67 sn831=true := by
  decide +kernel

def sn824 : State := ⟨1,9,8,3,[⟨0,3,8⟩,⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n824 : Phys.check 8 68 sn824=true := by
  have ks : children sn824=[sn825,sn826,sn827,sn828,sn829,sn830,sn831] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n825,n826,n827,n828,n829,n830,n831]

def sn822 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n822 : Phys.check 8 69 sn822=true := by
  have ks : children sn822=[sn823,sn824] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n823,n824]

def sn832 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n832 : Phys.check 8 69 sn832=true := by
  decide +kernel

def sn821 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n821 : Phys.check 8 70 sn821=true := by
  have ks : children sn821=[sn822,sn832] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n822,n832]

def sn833 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n833 : Phys.check 8 70 sn833=true := by
  decide +kernel

def sn820 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n820 : Phys.check 8 71 sn820=true := by
  have ks : children sn820=[sn821,sn833] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n821,n833]

def sn835 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n835 : Phys.check 8 70 sn835=true := by
  decide +kernel

def sn836 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n836 : Phys.check 8 70 sn836=true := by
  decide +kernel

def sn834 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n834 : Phys.check 8 71 sn834=true := by
  have ks : children sn834=[sn835,sn836] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n835,n836]

def sn842 : State := ⟨0,10,13,4,[⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n842 : Phys.check 8 66 sn842=true := by
  decide +kernel

def sn844 : State := ⟨0,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n844 : Phys.check 8 65 sn844=true := by
  decide +kernel

def sn845 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n845 : Phys.check 8 65 sn845=true := by
  decide +kernel

def sn846 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n846 : Phys.check 8 65 sn846=true := by
  decide +kernel

def sn847 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,10⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n847 : Phys.check 8 65 sn847=true := by
  decide +kernel

def sn848 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n848 : Phys.check 8 65 sn848=true := by
  decide +kernel

def sn850 : State := ⟨1,13,16,3,[⟨2,3,(-10)⟩,⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n850 : Phys.check 8 64 sn850=true := by
  decide +kernel

def sn851 : State := ⟨3,13,16,3,[⟨2,3,(-10)⟩,⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],6⟩
theorem n851 : Phys.check 8 64 sn851=true := by
  decide +kernel

def sn852 : State := ⟨3,13,16,3,[⟨2,3,(-10)⟩,⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,4⟩,⟨0,1,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n852 : Phys.check 8 64 sn852=true := by
  decide +kernel

def sn853 : State := ⟨3,13,16,3,[⟨2,3,(-10)⟩,⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,1,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n853 : Phys.check 8 64 sn853=true := by
  decide +kernel

def sn849 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n849 : Phys.check 8 65 sn849=true := by
  have ks : children sn849=[sn850,sn851,sn852,sn853,sn852] := rfl
  apply Phys.branchCertificate (f:=64) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n850,n851,n852,n853]

def sn854 : State := ⟨2,12,14,3,[⟨1,3,2⟩,⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,14⟩,⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n854 : Phys.check 8 65 sn854=true := by
  decide +kernel

def sn843 : State := ⟨1,11,13,3,[⟨0,3,13⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n843 : Phys.check 8 66 sn843=true := by
  have ks : children sn843=[sn844,sn845,sn846,sn847,sn848,sn849,sn854] := rfl
  apply Phys.branchCertificate (f:=65) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n844,n845,n846,n847,n848,n849,n854]

def sn841 : State := ⟨0,10,13,3,[⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n841 : Phys.check 8 67 sn841=true := by
  have ks : children sn841=[sn842,sn843] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n842,n843]

def sn856 : State := ⟨0,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n856 : Phys.check 8 66 sn856=true := by
  decide +kernel

def sn857 : State := ⟨2,12,14,2,[⟨1,2,2⟩,⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n857 : Phys.check 8 66 sn857=true := by
  decide +kernel

def sn855 : State := ⟨1,11,13,2,[⟨0,2,13⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n855 : Phys.check 8 67 sn855=true := by
  have ks : children sn855=[sn856,sn857] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n856,n857]

def sn840 : State := ⟨0,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n840 : Phys.check 8 68 sn840=true := by
  have ks : children sn840=[sn841,sn855] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n841,n855]

def sn859 : State := ⟨1,11,15,2,[⟨2,2,(-7)⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n859 : Phys.check 8 67 sn859=true := by
  decide +kernel

def sn860 : State := ⟨3,11,15,2,[⟨2,2,(-7)⟩,⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n860 : Phys.check 8 67 sn860=true := by
  decide +kernel

def sn858 : State := ⟨2,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n858 : Phys.check 8 68 sn858=true := by
  have ks : children sn858=[sn859,sn860] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n859,n860]

def sn839 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n839 : Phys.check 8 69 sn839=true := by
  have ks : children sn839=[sn840,sn858] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n840,n858]

def sn862 : State := ⟨2,10,15,2,[⟨3,2,(-15)⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n862 : Phys.check 8 68 sn862=true := by
  decide +kernel

def sn863 : State := ⟨4,10,15,2,[⟨3,2,(-15)⟩,⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n863 : Phys.check 8 68 sn863=true := by
  decide +kernel

def sn861 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n861 : Phys.check 8 69 sn861=true := by
  have ks : children sn861=[sn862,sn863] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n862,n863]

def sn838 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n838 : Phys.check 8 70 sn838=true := by
  have ks : children sn838=[sn839,sn861] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n839,n861]

def sn866 : State := ⟨2,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n866 : Phys.check 8 68 sn866=true := by
  decide +kernel

def sn867 : State := ⟨4,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n867 : Phys.check 8 68 sn867=true := by
  decide +kernel

def sn871 : State := ⟨1,13,26,2,[⟨2,2,0⟩,⟨3,2,(-12)⟩,⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n871 : Phys.check 8 65 sn871=true := by
  decide +kernel

def sn872 : State := ⟨3,13,26,2,[⟨2,2,0⟩,⟨3,2,(-12)⟩,⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n872 : Phys.check 8 65 sn872=true := by
  decide +kernel

def sn870 : State := ⟨2,12,24,2,[⟨3,2,(-12)⟩,⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n870 : Phys.check 8 66 sn870=true := by
  have ks : children sn870=[sn871,sn872] := rfl
  apply Phys.branchCertificate (f:=65) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n871,n872]

def sn873 : State := ⟨4,12,24,2,[⟨3,2,(-12)⟩,⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n873 : Phys.check 8 66 sn873=true := by
  decide +kernel

def sn869 : State := ⟨3,11,21,2,[⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n869 : Phys.check 8 67 sn869=true := by
  have ks : children sn869=[sn870,sn873] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n870,n873]

def sn874 : State := ⟨5,11,21,2,[⟨4,2,(-23)⟩,⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n874 : Phys.check 8 67 sn874=true := by
  decide +kernel

def sn868 : State := ⟨4,10,17,2,[⟨3,2,(-13)⟩,⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n868 : Phys.check 8 68 sn868=true := by
  have ks : children sn868=[sn869,sn874] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n869,n874]

def sn865 : State := ⟨3,9,14,2,[⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n865 : Phys.check 8 69 sn865=true := by
  have ks : children sn865=[sn866,sn867,sn868] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n866,n867,n868]

def sn875 : State := ⟨5,9,14,2,[⟨4,2,(-22)⟩,⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],5⟩
theorem n875 : Phys.check 8 69 sn875=true := by
  decide +kernel

def sn864 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n864 : Phys.check 8 70 sn864=true := by
  have ks : children sn864=[sn865,sn875] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n865,n875]

def sn837 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n837 : Phys.check 8 71 sn837=true := by
  have ks : children sn837=[sn838,sn864] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n838,n864]

def sn819 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n819 : Phys.check 8 72 sn819=true := by
  have ks : children sn819=[sn820,sn834,sn837] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n820,n834,n837]

def sn778 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n778 : Phys.check 8 73 sn778=true := by
  have ks : children sn778=[sn779,sn794,sn819] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n779,n794,n819]

def sn880 : State := ⟨0,6,7,4,[⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n880 : Phys.check 8 70 sn880=true := by
  decide +kernel

def sn882 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n882 : Phys.check 8 69 sn882=true := by
  decide +kernel

def sn883 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n883 : Phys.check 8 69 sn883=true := by
  decide +kernel

def sn886 : State := ⟨0,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],6⟩
theorem n886 : Phys.check 8 67 sn886=true := by
  decide +kernel

def sn887 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],6⟩
theorem n887 : Phys.check 8 67 sn887=true := by
  decide +kernel

def sn888 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,11⟩,⟨0,2,3,1⟩,⟨0,1,2,1⟩],5⟩
theorem n888 : Phys.check 8 67 sn888=true := by
  decide +kernel

def sn885 : State := ⟨1,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],5⟩
theorem n885 : Phys.check 8 68 sn885=true := by
  have ks : children sn885=[sn886,sn887,sn888] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n886,n887,n888]

def sn889 : State := ⟨3,9,10,3,[⟨2,3,(-8)⟩,⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],6⟩
theorem n889 : Phys.check 8 68 sn889=true := by
  decide +kernel

def sn884 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],5⟩
theorem n884 : Phys.check 8 69 sn884=true := by
  have ks : children sn884=[sn885,sn889] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n885,n889]

def sn890 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,8⟩,⟨0,1,2,1⟩],5⟩
theorem n890 : Phys.check 8 69 sn890=true := by
  decide +kernel

def sn891 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,1,2,1⟩],5⟩
theorem n891 : Phys.check 8 69 sn891=true := by
  decide +kernel

def sn892 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,1,2,1⟩],5⟩
theorem n892 : Phys.check 8 69 sn892=true := by
  decide +kernel

def sn881 : State := ⟨1,7,7,3,[⟨0,3,7⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n881 : Phys.check 8 70 sn881=true := by
  have ks : children sn881=[sn882,sn883,sn884,sn890,sn891,sn892] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n882,n883,n884,n890,n891,n892]

def sn879 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n879 : Phys.check 8 71 sn879=true := by
  have ks : children sn879=[sn880,sn881] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n880,n881]

def sn894 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n894 : Phys.check 8 70 sn894=true := by
  decide +kernel

def sn896 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n896 : Phys.check 8 69 sn896=true := by
  decide +kernel

def sn897 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n897 : Phys.check 8 69 sn897=true := by
  decide +kernel

def sn898 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n898 : Phys.check 8 69 sn898=true := by
  decide +kernel

def sn895 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n895 : Phys.check 8 70 sn895=true := by
  have ks : children sn895=[sn896,sn897,sn898] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n896,n897,n898]

def sn900 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n900 : Phys.check 8 69 sn900=true := by
  decide +kernel

def sn901 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n901 : Phys.check 8 69 sn901=true := by
  decide +kernel

def sn904 : State := ⟨1,11,15,2,[⟨2,2,(-7)⟩,⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n904 : Phys.check 8 67 sn904=true := by
  decide +kernel

def sn905 : State := ⟨3,11,15,2,[⟨2,2,(-7)⟩,⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n905 : Phys.check 8 67 sn905=true := by
  decide +kernel

def sn903 : State := ⟨2,10,13,2,[⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n903 : Phys.check 8 68 sn903=true := by
  have ks : children sn903=[sn904,sn905] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n904,n905]

def sn906 : State := ⟨4,10,13,2,[⟨3,2,(-17)⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n906 : Phys.check 8 68 sn906=true := by
  decide +kernel

def sn902 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n902 : Phys.check 8 69 sn902=true := by
  have ks : children sn902=[sn903,sn906] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n903,n906]

def sn899 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n899 : Phys.check 8 70 sn899=true := by
  have ks : children sn899=[sn900,sn901,sn902] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n900,n901,n902]

def sn893 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n893 : Phys.check 8 71 sn893=true := by
  have ks : children sn893=[sn894,sn895,sn899] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n894,n895,n899]

def sn878 : State := ⟨0,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n878 : Phys.check 8 72 sn878=true := by
  have ks : children sn878=[sn879,sn893] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n879,n893]

def sn910 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n910 : Phys.check 8 69 sn910=true := by
  decide +kernel

def sn911 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n911 : Phys.check 8 69 sn911=true := by
  decide +kernel

def sn909 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n909 : Phys.check 8 70 sn909=true := by
  have ks : children sn909=[sn910,sn911] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n910,n911]

def sn912 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n912 : Phys.check 8 70 sn912=true := by
  decide +kernel

def sn914 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩,⟨0,1,2,1⟩],4⟩
theorem n914 : Phys.check 8 69 sn914=true := by
  decide +kernel

def sn915 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩,⟨0,1,2,1⟩],5⟩
theorem n915 : Phys.check 8 69 sn915=true := by
  decide +kernel

def sn913 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩,⟨0,1,2,1⟩],4⟩
theorem n913 : Phys.check 8 70 sn913=true := by
  have ks : children sn913=[sn914,sn915] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n914,n915]

def sn908 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n908 : Phys.check 8 71 sn908=true := by
  have ks : children sn908=[sn909,sn912,sn913] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n909,n912,n913]

def sn917 : State := ⟨2,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n917 : Phys.check 8 70 sn917=true := by
  decide +kernel

def sn918 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n918 : Phys.check 8 70 sn918=true := by
  decide +kernel

def sn919 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n919 : Phys.check 8 70 sn919=true := by
  decide +kernel

def sn916 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n916 : Phys.check 8 71 sn916=true := by
  have ks : children sn916=[sn917,sn918,sn919] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n917,n918,n919]

def sn907 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n907 : Phys.check 8 72 sn907=true := by
  have ks : children sn907=[sn908,sn916] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n908,n916]

def sn920 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩,⟨0,1,2,1⟩],3⟩
theorem n920 : Phys.check 8 72 sn920=true := by
  decide +kernel

def sn877 : State := ⟨1,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n877 : Phys.check 8 73 sn877=true := by
  have ks : children sn877=[sn878,sn907,sn920] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n878,n907,n920]

def sn924 : State := ⟨0,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n924 : Phys.check 8 70 sn924=true := by
  decide +kernel

def sn925 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n925 : Phys.check 8 70 sn925=true := by
  decide +kernel

def sn926 : State := ⟨2,8,12,2,[⟨1,2,4⟩,⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,12⟩,⟨0,1,2,1⟩],4⟩
theorem n926 : Phys.check 8 70 sn926=true := by
  decide +kernel

def sn923 : State := ⟨1,7,11,2,[⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n923 : Phys.check 8 71 sn923=true := by
  have ks : children sn923=[sn924,sn925,sn926] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n924,n925,n926]

def sn927 : State := ⟨3,7,11,2,[⟨2,2,(-3)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n927 : Phys.check 8 71 sn927=true := by
  decide +kernel

def sn922 : State := ⟨2,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n922 : Phys.check 8 72 sn922=true := by
  have ks : children sn922=[sn923,sn927] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n923,n927]

def sn928 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n928 : Phys.check 8 72 sn928=true := by
  decide +kernel

def sn934 : State := ⟨0,10,19,3,[⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n934 : Phys.check 8 67 sn934=true := by
  decide +kernel

def sn936 : State := ⟨0,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n936 : Phys.check 8 66 sn936=true := by
  decide +kernel

def sn937 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n937 : Phys.check 8 66 sn937=true := by
  decide +kernel

def sn938 : State := ⟨2,12,20,2,[⟨1,2,8⟩,⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,20⟩,⟨0,1,2,1⟩],5⟩
theorem n938 : Phys.check 8 66 sn938=true := by
  decide +kernel

def sn935 : State := ⟨1,11,19,2,[⟨0,2,19⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n935 : Phys.check 8 67 sn935=true := by
  have ks : children sn935=[sn936,sn937,sn938] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n936,n937,n938]

def sn933 : State := ⟨0,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n933 : Phys.check 8 68 sn933=true := by
  have ks : children sn933=[sn934,sn935] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n934,n935]

def sn939 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n939 : Phys.check 8 68 sn939=true := by
  decide +kernel

def sn941 : State := ⟨1,11,21,2,[⟨2,2,(-1)⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,1⟩],4⟩
theorem n941 : Phys.check 8 67 sn941=true := by
  decide +kernel

def sn942 : State := ⟨3,11,21,2,[⟨2,2,(-1)⟩,⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,1⟩],5⟩
theorem n942 : Phys.check 8 67 sn942=true := by
  decide +kernel

def sn940 : State := ⟨2,10,19,2,[⟨1,2,9⟩,⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,19⟩,⟨0,1,2,1⟩],4⟩
theorem n940 : Phys.check 8 68 sn940=true := by
  have ks : children sn940=[sn941,sn942] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n941,n942]

def sn932 : State := ⟨1,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n932 : Phys.check 8 69 sn932=true := by
  have ks : children sn932=[sn933,sn939,sn940] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n933,n939,n940]

def sn943 : State := ⟨3,9,18,2,[⟨2,2,0⟩,⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n943 : Phys.check 8 69 sn943=true := by
  decide +kernel

def sn931 : State := ⟨2,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n931 : Phys.check 8 70 sn931=true := by
  have ks : children sn931=[sn932,sn943] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n932,n943]

def sn944 : State := ⟨4,8,16,2,[⟨3,2,(-8)⟩,⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n944 : Phys.check 8 70 sn944=true := by
  decide +kernel

def sn930 : State := ⟨3,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n930 : Phys.check 8 71 sn930=true := by
  have ks : children sn930=[sn931,sn944] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n931,n944]

def sn945 : State := ⟨5,7,13,2,[⟨4,2,(-15)⟩,⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n945 : Phys.check 8 71 sn945=true := by
  decide +kernel

def sn929 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n929 : Phys.check 8 72 sn929=true := by
  have ks : children sn929=[sn930,sn945] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n930,n945]

def sn921 : State := ⟨3,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n921 : Phys.check 8 73 sn921=true := by
  have ks : children sn921=[sn922,sn928,sn929] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n922,n928,n929]

def sn876 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n876 : Phys.check 8 74 sn876=true := by
  have ks : children sn876=[sn877,sn921] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n877,n921]

def sn946 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩,⟨0,1,2,1⟩],2⟩
theorem n946 : Phys.check 8 74 sn946=true := by
  decide +kernel

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_06 :
    RecamanExcursionBand.Phys.check 8 73 (⟨1,5,4,2,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 74 (⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 74 (⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩,⟨0,1,2,1⟩],2⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n778,RecamanExcursionBand.Cert8.n876,RecamanExcursionBand.Cert8.n946⟩
