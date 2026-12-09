import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_24

Topic: combinatorics   Node: 4b0cd0a47fca

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: ordinary rise, ordinary rise, descent, descent, floor excursion / ordinary rise, ordinary rise, descent, descent, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn3700 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3700 : Phys.check 8 72 sn3700=true := by
  decide +kernel

def sn3702 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3702 : Phys.check 8 71 sn3702=true := by
  decide +kernel

def sn3703 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3703 : Phys.check 8 71 sn3703=true := by
  decide +kernel

def sn3704 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n3704 : Phys.check 8 71 sn3704=true := by
  decide +kernel

def sn3705 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩],5⟩
theorem n3705 : Phys.check 8 71 sn3705=true := by
  decide +kernel

def sn3701 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3701 : Phys.check 8 72 sn3701=true := by
  have ks : children sn3701=[sn3702,sn3703,sn3704,sn3705] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3702,n3703,n3704,n3705]

def sn3699 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3699 : Phys.check 8 73 sn3699=true := by
  have ks : children sn3699=[sn3700,sn3701] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3700,n3701]

def sn3708 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3708 : Phys.check 8 71 sn3708=true := by
  decide +kernel

def sn3709 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3709 : Phys.check 8 71 sn3709=true := by
  decide +kernel

def sn3707 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3707 : Phys.check 8 72 sn3707=true := by
  have ks : children sn3707=[sn3708,sn3709] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3708,n3709]

def sn3712 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3712 : Phys.check 8 70 sn3712=true := by
  decide +kernel

def sn3713 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3713 : Phys.check 8 70 sn3713=true := by
  decide +kernel

def sn3714 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n3714 : Phys.check 8 70 sn3714=true := by
  decide +kernel

def sn3715 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩],5⟩
theorem n3715 : Phys.check 8 70 sn3715=true := by
  decide +kernel

def sn3716 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩],5⟩
theorem n3716 : Phys.check 8 70 sn3716=true := by
  decide +kernel

def sn3711 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3711 : Phys.check 8 71 sn3711=true := by
  have ks : children sn3711=[sn3712,sn3713,sn3714,sn3715,sn3716] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3712,n3713,n3714,n3715,n3716]

def sn3717 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3717 : Phys.check 8 71 sn3717=true := by
  decide +kernel

def sn3710 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3710 : Phys.check 8 72 sn3710=true := by
  have ks : children sn3710=[sn3711,sn3717] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3711,n3717]

def sn3721 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n3721 : Phys.check 8 69 sn3721=true := by
  decide +kernel

def sn3722 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3722 : Phys.check 8 69 sn3722=true := by
  decide +kernel

def sn3720 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3720 : Phys.check 8 70 sn3720=true := by
  have ks : children sn3720=[sn3721,sn3722] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3721,n3722]

def sn3724 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3724 : Phys.check 8 69 sn3724=true := by
  decide +kernel

def sn3725 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],6⟩
theorem n3725 : Phys.check 8 69 sn3725=true := by
  decide +kernel

def sn3723 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3723 : Phys.check 8 70 sn3723=true := by
  have ks : children sn3723=[sn3724,sn3725] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3724,n3725]

def sn3726 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩,⟨0,1,2,1⟩],4⟩
theorem n3726 : Phys.check 8 70 sn3726=true := by
  decide +kernel

def sn3730 : State := ⟨0,10,11,3,[⟨0,2,11⟩,⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],6⟩
theorem n3730 : Phys.check 8 67 sn3730=true := by
  decide +kernel

def sn3731 : State := ⟨1,11,11,2,[⟨0,2,11⟩,⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n3731 : Phys.check 8 67 sn3731=true := by
  decide +kernel

def sn3729 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n3729 : Phys.check 8 68 sn3729=true := by
  have ks : children sn3729=[sn3730,sn3731] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3730,n3731]

def sn3732 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n3732 : Phys.check 8 68 sn3732=true := by
  decide +kernel

def sn3728 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n3728 : Phys.check 8 69 sn3728=true := by
  have ks : children sn3728=[sn3729,sn3732] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3729,n3732]

def sn3733 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],5⟩
theorem n3733 : Phys.check 8 69 sn3733=true := by
  decide +kernel

def sn3727 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,1,2,1⟩],4⟩
theorem n3727 : Phys.check 8 70 sn3727=true := by
  have ks : children sn3727=[sn3728,sn3733] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3728,n3733]

def sn3719 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n3719 : Phys.check 8 71 sn3719=true := by
  have ks : children sn3719=[sn3720,sn3723,sn3726,sn3727] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3720,n3723,n3726,n3727]

def sn3734 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3734 : Phys.check 8 71 sn3734=true := by
  decide +kernel

def sn3718 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n3718 : Phys.check 8 72 sn3718=true := by
  have ks : children sn3718=[sn3719,sn3734] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3719,n3734]

def sn3737 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n3737 : Phys.check 8 70 sn3737=true := by
  decide +kernel

def sn3738 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n3738 : Phys.check 8 70 sn3738=true := by
  decide +kernel

def sn3740 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩],4⟩
theorem n3740 : Phys.check 8 69 sn3740=true := by
  decide +kernel

def sn3741 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩],5⟩
theorem n3741 : Phys.check 8 69 sn3741=true := by
  decide +kernel

def sn3739 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩],4⟩
theorem n3739 : Phys.check 8 70 sn3739=true := by
  have ks : children sn3739=[sn3740,sn3741] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3740,n3741]

def sn3736 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n3736 : Phys.check 8 71 sn3736=true := by
  have ks : children sn3736=[sn3737,sn3738,sn3739] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3737,n3738,n3739]

def sn3742 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],5⟩
theorem n3742 : Phys.check 8 71 sn3742=true := by
  decide +kernel

def sn3735 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n3735 : Phys.check 8 72 sn3735=true := by
  have ks : children sn3735=[sn3736,sn3742] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3736,n3742]

def sn3706 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3706 : Phys.check 8 73 sn3706=true := by
  have ks : children sn3706=[sn3707,sn3710,sn3718,sn3735] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3707,n3710,n3718,n3735]

def sn3698 : State := ⟨0,4,4,2,[⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3698 : Phys.check 8 74 sn3698=true := by
  have ks : children sn3698=[sn3699,sn3706] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3699,n3706]

def sn3746 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3746 : Phys.check 8 71 sn3746=true := by
  decide +kernel

def sn3748 : State := ⟨0,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3748 : Phys.check 8 70 sn3748=true := by
  decide +kernel

def sn3749 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3749 : Phys.check 8 70 sn3749=true := by
  decide +kernel

def sn3750 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3750 : Phys.check 8 70 sn3750=true := by
  decide +kernel

def sn3751 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩],5⟩
theorem n3751 : Phys.check 8 70 sn3751=true := by
  decide +kernel

def sn3752 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n3752 : Phys.check 8 70 sn3752=true := by
  decide +kernel

def sn3753 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,6⟩],5⟩
theorem n3753 : Phys.check 8 70 sn3753=true := by
  decide +kernel

def sn3747 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3747 : Phys.check 8 71 sn3747=true := by
  have ks : children sn3747=[sn3748,sn3749,sn3750,sn3751,sn3752,sn3753] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3748,n3749,n3750,n3751,n3752,n3753]

def sn3745 : State := ⟨0,6,5,2,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3745 : Phys.check 8 72 sn3745=true := by
  have ks : children sn3745=[sn3746,sn3747] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3746,n3747]

def sn3756 : State := ⟨0,8,6,2,[⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3756 : Phys.check 8 70 sn3756=true := by
  decide +kernel

def sn3757 : State := ⟨1,9,6,1,[⟨0,1,6⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3757 : Phys.check 8 70 sn3757=true := by
  decide +kernel

def sn3755 : State := ⟨0,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3755 : Phys.check 8 71 sn3755=true := by
  have ks : children sn3755=[sn3756,sn3757] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3756,n3757]

def sn3759 : State := ⟨1,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3759 : Phys.check 8 70 sn3759=true := by
  decide +kernel

def sn3760 : State := ⟨3,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3760 : Phys.check 8 70 sn3760=true := by
  decide +kernel

def sn3763 : State := ⟨1,11,13,1,[⟨2,1,(-9)⟩,⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3763 : Phys.check 8 68 sn3763=true := by
  decide +kernel

def sn3764 : State := ⟨3,11,13,1,[⟨2,1,(-9)⟩,⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3764 : Phys.check 8 68 sn3764=true := by
  decide +kernel

def sn3765 : State := ⟨3,11,13,1,[⟨2,1,(-9)⟩,⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩],5⟩
theorem n3765 : Phys.check 8 68 sn3765=true := by
  decide +kernel

def sn3762 : State := ⟨2,10,11,1,[⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3762 : Phys.check 8 69 sn3762=true := by
  have ks : children sn3762=[sn3763,sn3764,sn3765] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3763,n3764,n3765]

def sn3766 : State := ⟨4,10,11,1,[⟨3,1,(-19)⟩,⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3766 : Phys.check 8 69 sn3766=true := by
  decide +kernel

def sn3761 : State := ⟨3,9,8,1,[⟨2,1,(-10)⟩,⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3761 : Phys.check 8 70 sn3761=true := by
  have ks : children sn3761=[sn3762,sn3766] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3762,n3766]

def sn3758 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3758 : Phys.check 8 71 sn3758=true := by
  have ks : children sn3758=[sn3759,sn3760,sn3761] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3759,n3760,n3761]

def sn3767 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],4⟩
theorem n3767 : Phys.check 8 71 sn3767=true := by
  decide +kernel

def sn3768 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,6⟩],4⟩
theorem n3768 : Phys.check 8 71 sn3768=true := by
  decide +kernel

def sn3754 : State := ⟨1,7,5,1,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3754 : Phys.check 8 72 sn3754=true := by
  have ks : children sn3754=[sn3755,sn3758,sn3767,sn3768] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3755,n3758,n3767,n3768]

def sn3744 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3744 : Phys.check 8 73 sn3744=true := by
  have ks : children sn3744=[sn3745,sn3754] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3745,n3754]

def sn3772 : State := ⟨0,8,8,2,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3772 : Phys.check 8 70 sn3772=true := by
  decide +kernel

def sn3773 : State := ⟨1,9,8,1,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3773 : Phys.check 8 70 sn3773=true := by
  decide +kernel

def sn3771 : State := ⟨0,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3771 : Phys.check 8 71 sn3771=true := by
  have ks : children sn3771=[sn3772,sn3773] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3772,n3773]

def sn3775 : State := ⟨1,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3775 : Phys.check 8 70 sn3775=true := by
  decide +kernel

def sn3776 : State := ⟨3,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3776 : Phys.check 8 70 sn3776=true := by
  decide +kernel

def sn3774 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3774 : Phys.check 8 71 sn3774=true := by
  have ks : children sn3774=[sn3775,sn3776] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3775,n3776]

def sn3777 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],4⟩
theorem n3777 : Phys.check 8 71 sn3777=true := by
  decide +kernel

def sn3778 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,8⟩],4⟩
theorem n3778 : Phys.check 8 71 sn3778=true := by
  decide +kernel

def sn3770 : State := ⟨1,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3770 : Phys.check 8 72 sn3770=true := by
  have ks : children sn3770=[sn3771,sn3774,sn3777,sn3778] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3771,n3774,n3777,n3778]

def sn3781 : State := ⟨1,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3781 : Phys.check 8 70 sn3781=true := by
  decide +kernel

def sn3782 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3782 : Phys.check 8 70 sn3782=true := by
  decide +kernel

def sn3783 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩],5⟩
theorem n3783 : Phys.check 8 70 sn3783=true := by
  decide +kernel

def sn3784 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,4⟩],5⟩
theorem n3784 : Phys.check 8 70 sn3784=true := by
  decide +kernel

def sn3780 : State := ⟨2,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3780 : Phys.check 8 71 sn3780=true := by
  have ks : children sn3780=[sn3781,sn3782,sn3783,sn3784] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3781,n3782,n3783,n3784]

def sn3785 : State := ⟨4,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3785 : Phys.check 8 71 sn3785=true := by
  decide +kernel

def sn3779 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3779 : Phys.check 8 72 sn3779=true := by
  have ks : children sn3779=[sn3780,sn3785] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3780,n3785]

def sn3769 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3769 : Phys.check 8 73 sn3769=true := by
  have ks : children sn3769=[sn3770,sn3779] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3770,n3779]

def sn3790 : State := ⟨0,8,8,3,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
theorem n3790 : Phys.check 8 69 sn3790=true := by
  decide +kernel

def sn3792 : State := ⟨0,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
theorem n3792 : Phys.check 8 68 sn3792=true := by
  decide +kernel

def sn3793 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],6⟩
theorem n3793 : Phys.check 8 68 sn3793=true := by
  decide +kernel

def sn3794 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],5⟩
theorem n3794 : Phys.check 8 68 sn3794=true := by
  decide +kernel

def sn3795 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩,⟨0,0,1,1⟩],5⟩
theorem n3795 : Phys.check 8 68 sn3795=true := by
  decide +kernel

def sn3796 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],5⟩
theorem n3796 : Phys.check 8 68 sn3796=true := by
  decide +kernel

def sn3797 : State := ⟨2,10,9,2,[⟨1,2,(-1)⟩,⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,9⟩,⟨0,0,1,1⟩],5⟩
theorem n3797 : Phys.check 8 68 sn3797=true := by
  decide +kernel

def sn3791 : State := ⟨1,9,8,2,[⟨0,2,8⟩,⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3791 : Phys.check 8 69 sn3791=true := by
  have ks : children sn3791=[sn3792,sn3793,sn3794,sn3795,sn3796,sn3797] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3792,n3793,n3794,n3795,n3796,n3797]

def sn3789 : State := ⟨0,8,8,2,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3789 : Phys.check 8 70 sn3789=true := by
  have ks : children sn3789=[sn3790,sn3791] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3790,n3791]

def sn3798 : State := ⟨1,9,8,1,[⟨0,1,8⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3798 : Phys.check 8 70 sn3798=true := by
  decide +kernel

def sn3788 : State := ⟨0,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3788 : Phys.check 8 71 sn3788=true := by
  have ks : children sn3788=[sn3789,sn3798] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3789,n3798]

def sn3801 : State := ⟨0,10,11,1,[⟨1,1,1⟩,⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3801 : Phys.check 8 69 sn3801=true := by
  decide +kernel

def sn3802 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3802 : Phys.check 8 69 sn3802=true := by
  decide +kernel

def sn3800 : State := ⟨1,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3800 : Phys.check 8 70 sn3800=true := by
  have ks : children sn3800=[sn3801,sn3802] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3801,n3802]

def sn3803 : State := ⟨3,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3803 : Phys.check 8 70 sn3803=true := by
  decide +kernel

def sn3799 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3799 : Phys.check 8 71 sn3799=true := by
  have ks : children sn3799=[sn3800,sn3803] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3800,n3803]

def sn3787 : State := ⟨1,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n3787 : Phys.check 8 72 sn3787=true := by
  have ks : children sn3787=[sn3788,sn3799] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3788,n3799]

def sn3806 : State := ⟨1,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3806 : Phys.check 8 70 sn3806=true := by
  decide +kernel

def sn3807 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3807 : Phys.check 8 70 sn3807=true := by
  decide +kernel

def sn3809 : State := ⟨2,10,15,1,[⟨3,1,(-15)⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],4⟩
theorem n3809 : Phys.check 8 69 sn3809=true := by
  decide +kernel

def sn3810 : State := ⟨4,10,15,1,[⟨3,1,(-15)⟩,⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],5⟩
theorem n3810 : Phys.check 8 69 sn3810=true := by
  decide +kernel

def sn3808 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,3⟩,⟨0,0,1,1⟩],4⟩
theorem n3808 : Phys.check 8 70 sn3808=true := by
  have ks : children sn3808=[sn3809,sn3810] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3809,n3810]

def sn3811 : State := ⟨3,9,12,1,[⟨2,1,(-6)⟩,⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨1,0,1,4⟩,⟨0,0,1,1⟩],4⟩
theorem n3811 : Phys.check 8 70 sn3811=true := by
  decide +kernel

def sn3805 : State := ⟨2,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3805 : Phys.check 8 71 sn3805=true := by
  have ks : children sn3805=[sn3806,sn3807,sn3808,sn3811] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3806,n3807,n3808,n3811]

def sn3812 : State := ⟨4,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3812 : Phys.check 8 71 sn3812=true := by
  decide +kernel

def sn3804 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3804 : Phys.check 8 72 sn3804=true := by
  have ks : children sn3804=[sn3805,sn3812] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3805,n3812]

def sn3786 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n3786 : Phys.check 8 73 sn3786=true := by
  have ks : children sn3786=[sn3787,sn3804] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3787,n3804]

def sn3813 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,5⟩],3⟩
theorem n3813 : Phys.check 8 73 sn3813=true := by
  decide +kernel

def sn3743 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3743 : Phys.check 8 74 sn3743=true := by
  have ks : children sn3743=[sn3744,sn3769,sn3786,sn3813] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3744,n3769,n3786,n3813]

def sn3697 : State := ⟨0,4,4,1,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3697 : Phys.check 8 75 sn3697=true := by
  have ks : children sn3697=[sn3698,sn3743] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3698,n3743]

def sn3818 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3818 : Phys.check 8 71 sn3818=true := by
  decide +kernel

def sn3820 : State := ⟨0,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3820 : Phys.check 8 70 sn3820=true := by
  decide +kernel

def sn3821 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3821 : Phys.check 8 70 sn3821=true := by
  decide +kernel

def sn3822 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3822 : Phys.check 8 70 sn3822=true := by
  decide +kernel

def sn3823 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n3823 : Phys.check 8 70 sn3823=true := by
  decide +kernel

def sn3824 : State := ⟨2,8,6,2,[⟨1,2,(-2)⟩,⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,6⟩],5⟩
theorem n3824 : Phys.check 8 70 sn3824=true := by
  decide +kernel

def sn3819 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3819 : Phys.check 8 71 sn3819=true := by
  have ks : children sn3819=[sn3820,sn3821,sn3822,sn3823,sn3824] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3820,n3821,n3822,n3823,n3824]

def sn3817 : State := ⟨0,6,5,2,[⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3817 : Phys.check 8 72 sn3817=true := by
  have ks : children sn3817=[sn3818,sn3819] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3818,n3819]

def sn3826 : State := ⟨0,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3826 : Phys.check 8 71 sn3826=true := by
  decide +kernel

def sn3827 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3827 : Phys.check 8 71 sn3827=true := by
  decide +kernel

def sn3828 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3828 : Phys.check 8 71 sn3828=true := by
  decide +kernel

def sn3829 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],4⟩
theorem n3829 : Phys.check 8 71 sn3829=true := by
  decide +kernel

def sn3830 : State := ⟨2,8,6,1,[⟨1,1,(-2)⟩,⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,6⟩],4⟩
theorem n3830 : Phys.check 8 71 sn3830=true := by
  decide +kernel

def sn3825 : State := ⟨1,7,5,1,[⟨0,1,5⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3825 : Phys.check 8 72 sn3825=true := by
  have ks : children sn3825=[sn3826,sn3827,sn3828,sn3829,sn3830] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3826,n3827,n3828,n3829,n3830]

def sn3816 : State := ⟨0,6,5,1,[⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3816 : Phys.check 8 73 sn3816=true := by
  have ks : children sn3816=[sn3817,sn3825] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3817,n3825]

def sn3833 : State := ⟨0,8,6,1,[⟨0,0,6⟩,⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3833 : Phys.check 8 71 sn3833=true := by
  decide +kernel

def sn3834 : State := ⟨1,9,6,0,[⟨0,0,6⟩,⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3834 : Phys.check 8 71 sn3834=true := by
  decide +kernel

def sn3832 : State := ⟨0,8,6,0,[⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3832 : Phys.check 8 72 sn3832=true := by
  have ks : children sn3832=[sn3833,sn3834] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3833,n3834]

def sn3836 : State := ⟨1,9,8,0,[⟨2,0,(-10)⟩,⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3836 : Phys.check 8 71 sn3836=true := by
  decide +kernel

def sn3837 : State := ⟨3,9,8,0,[⟨2,0,(-10)⟩,⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3837 : Phys.check 8 71 sn3837=true := by
  decide +kernel

def sn3838 : State := ⟨3,9,8,0,[⟨2,0,(-10)⟩,⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3838 : Phys.check 8 71 sn3838=true := by
  decide +kernel

def sn3835 : State := ⟨2,8,6,0,[⟨1,0,(-2)⟩,⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3835 : Phys.check 8 72 sn3835=true := by
  have ks : children sn3835=[sn3836,sn3837,sn3838,sn3838] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3836,n3837,n3838]

def sn3831 : State := ⟨1,7,5,0,[⟨0,0,5⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3831 : Phys.check 8 73 sn3831=true := by
  have ks : children sn3831=[sn3832,sn3835] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3832,n3835]

def sn3815 : State := ⟨0,6,5,0,[⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3815 : Phys.check 8 74 sn3815=true := by
  have ks : children sn3815=[sn3816,sn3831] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3816,n3831]

def sn3842 : State := ⟨0,8,8,1,[⟨0,0,8⟩,⟨1,0,0⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3842 : Phys.check 8 71 sn3842=true := by
  decide +kernel

def sn3843 : State := ⟨1,9,8,0,[⟨0,0,8⟩,⟨1,0,0⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3843 : Phys.check 8 71 sn3843=true := by
  decide +kernel

def sn3841 : State := ⟨0,8,8,0,[⟨1,0,0⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3841 : Phys.check 8 72 sn3841=true := by
  have ks : children sn3841=[sn3842,sn3843] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3842,n3843]

def sn3844 : State := ⟨2,8,8,0,[⟨1,0,0⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3844 : Phys.check 8 72 sn3844=true := by
  decide +kernel

def sn3840 : State := ⟨1,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3840 : Phys.check 8 73 sn3840=true := by
  have ks : children sn3840=[sn3841,sn3844] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3841,n3844]

def sn3846 : State := ⟨2,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3846 : Phys.check 8 72 sn3846=true := by
  decide +kernel

def sn3847 : State := ⟨4,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3847 : Phys.check 8 72 sn3847=true := by
  decide +kernel

def sn3845 : State := ⟨3,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3845 : Phys.check 8 73 sn3845=true := by
  have ks : children sn3845=[sn3846,sn3847] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3846,n3847]

def sn3853 : State := ⟨0,10,13,2,[⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3853 : Phys.check 8 68 sn3853=true := by
  decide +kernel

def sn3855 : State := ⟨0,12,14,1,[⟨1,1,2⟩,⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3855 : Phys.check 8 67 sn3855=true := by
  decide +kernel

def sn3856 : State := ⟨2,12,14,1,[⟨1,1,2⟩,⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3856 : Phys.check 8 67 sn3856=true := by
  decide +kernel

def sn3857 : State := ⟨2,12,14,1,[⟨1,1,2⟩,⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3857 : Phys.check 8 67 sn3857=true := by
  decide +kernel

def sn3858 : State := ⟨2,12,14,1,[⟨1,1,2⟩,⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,10⟩],5⟩
theorem n3858 : Phys.check 8 67 sn3858=true := by
  decide +kernel

def sn3859 : State := ⟨2,12,14,1,[⟨1,1,2⟩,⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,14⟩],5⟩
theorem n3859 : Phys.check 8 67 sn3859=true := by
  decide +kernel

def sn3854 : State := ⟨1,11,13,1,[⟨0,1,13⟩,⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3854 : Phys.check 8 68 sn3854=true := by
  have ks : children sn3854=[sn3855,sn3856,sn3857,sn3858,sn3859] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3855,n3856,n3857,n3858,n3859]

def sn3852 : State := ⟨0,10,13,1,[⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3852 : Phys.check 8 69 sn3852=true := by
  have ks : children sn3852=[sn3853,sn3854] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3853,n3854]

def sn3860 : State := ⟨1,11,13,0,[⟨0,0,13⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3860 : Phys.check 8 69 sn3860=true := by
  decide +kernel

def sn3851 : State := ⟨0,10,13,0,[⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3851 : Phys.check 8 70 sn3851=true := by
  have ks : children sn3851=[sn3852,sn3860] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3852,n3860]

def sn3862 : State := ⟨1,11,15,0,[⟨2,0,(-7)⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3862 : Phys.check 8 69 sn3862=true := by
  decide +kernel

def sn3863 : State := ⟨3,11,15,0,[⟨2,0,(-7)⟩,⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3863 : Phys.check 8 69 sn3863=true := by
  decide +kernel

def sn3861 : State := ⟨2,10,13,0,[⟨1,0,3⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3861 : Phys.check 8 70 sn3861=true := by
  have ks : children sn3861=[sn3862,sn3863] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3862,n3863]

def sn3850 : State := ⟨1,9,12,0,[⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3850 : Phys.check 8 71 sn3850=true := by
  have ks : children sn3850=[sn3851,sn3861] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3851,n3861]

def sn3865 : State := ⟨2,10,15,0,[⟨3,0,(-15)⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3865 : Phys.check 8 70 sn3865=true := by
  decide +kernel

def sn3866 : State := ⟨4,10,15,0,[⟨3,0,(-15)⟩,⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3866 : Phys.check 8 70 sn3866=true := by
  decide +kernel

def sn3864 : State := ⟨3,9,12,0,[⟨2,0,(-6)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3864 : Phys.check 8 71 sn3864=true := by
  have ks : children sn3864=[sn3865,sn3866] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3865,n3866]

def sn3849 : State := ⟨2,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3849 : Phys.check 8 72 sn3849=true := by
  have ks : children sn3849=[sn3850,sn3864] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3850,n3864]

def sn3869 : State := ⟨2,10,17,0,[⟨3,0,(-13)⟩,⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3869 : Phys.check 8 70 sn3869=true := by
  decide +kernel

def sn3870 : State := ⟨4,10,17,0,[⟨3,0,(-13)⟩,⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3870 : Phys.check 8 70 sn3870=true := by
  decide +kernel

def sn3872 : State := ⟨3,11,21,0,[⟨4,0,(-23)⟩,⟨3,0,(-13)⟩,⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3872 : Phys.check 8 69 sn3872=true := by
  decide +kernel

def sn3873 : State := ⟨5,11,21,0,[⟨4,0,(-23)⟩,⟨3,0,(-13)⟩,⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3873 : Phys.check 8 69 sn3873=true := by
  decide +kernel

def sn3871 : State := ⟨4,10,17,0,[⟨3,0,(-13)⟩,⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3871 : Phys.check 8 70 sn3871=true := by
  have ks : children sn3871=[sn3872,sn3873] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3872,n3873]

def sn3868 : State := ⟨3,9,14,0,[⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3868 : Phys.check 8 71 sn3868=true := by
  have ks : children sn3868=[sn3869,sn3870,sn3871] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3869,n3870,n3871]

def sn3874 : State := ⟨5,9,14,0,[⟨4,0,(-22)⟩,⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3874 : Phys.check 8 71 sn3874=true := by
  decide +kernel

def sn3867 : State := ⟨4,8,10,0,[⟨3,0,(-14)⟩,⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3867 : Phys.check 8 72 sn3867=true := by
  have ks : children sn3867=[sn3868,sn3874] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3868,n3874]

def sn3848 : State := ⟨3,7,7,0,[⟨2,0,(-7)⟩,⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3848 : Phys.check 8 73 sn3848=true := by
  have ks : children sn3848=[sn3849,sn3867] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3849,n3867]

def sn3839 : State := ⟨2,6,5,0,[⟨1,0,(-1)⟩,⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3839 : Phys.check 8 74 sn3839=true := by
  have ks : children sn3839=[sn3840,sn3845,sn3848] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3840,n3845,n3848]

def sn3814 : State := ⟨1,5,4,0,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3814 : Phys.check 8 75 sn3814=true := by
  have ks : children sn3814=[sn3815,sn3839] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3815,n3839]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_24 :
    RecamanExcursionBand.Phys.check 8 75 (⟨0,4,4,1,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 75 (⟨1,5,4,0,[⟨0,0,4⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n3697,RecamanExcursionBand.Cert8.n3814⟩
