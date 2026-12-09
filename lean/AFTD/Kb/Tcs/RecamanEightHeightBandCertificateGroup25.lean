import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_25

Topic: combinatorics   Node: 5f48a084f3d1

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: ordinary rise, ordinary rise, descent, ordinary rise / ordinary rise, ordinary rise, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn3880 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3880 : Phys.check 8 71 sn3880=true := by
  decide +kernel

def sn3882 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3882 : Phys.check 8 70 sn3882=true := by
  decide +kernel

def sn3883 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3883 : Phys.check 8 70 sn3883=true := by
  decide +kernel

def sn3884 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3884 : Phys.check 8 70 sn3884=true := by
  decide +kernel

def sn3885 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩],5⟩
theorem n3885 : Phys.check 8 70 sn3885=true := by
  decide +kernel

def sn3881 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3881 : Phys.check 8 71 sn3881=true := by
  have ks : children sn3881=[sn3882,sn3883,sn3884,sn3885] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3882,n3883,n3884,n3885]

def sn3879 : State := ⟨0,6,7,2,[⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3879 : Phys.check 8 72 sn3879=true := by
  have ks : children sn3879=[sn3880,sn3881] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3880,n3881]

def sn3887 : State := ⟨0,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3887 : Phys.check 8 71 sn3887=true := by
  decide +kernel

def sn3888 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3888 : Phys.check 8 71 sn3888=true := by
  decide +kernel

def sn3890 : State := ⟨1,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3890 : Phys.check 8 70 sn3890=true := by
  decide +kernel

def sn3891 : State := ⟨3,9,10,1,[⟨2,1,(-8)⟩,⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3891 : Phys.check 8 70 sn3891=true := by
  decide +kernel

def sn3889 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3889 : Phys.check 8 71 sn3889=true := by
  have ks : children sn3889=[sn3890,sn3891] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3890,n3891]

def sn3892 : State := ⟨2,8,8,1,[⟨1,1,0⟩,⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,8⟩],4⟩
theorem n3892 : Phys.check 8 71 sn3892=true := by
  decide +kernel

def sn3886 : State := ⟨1,7,7,1,[⟨0,1,7⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3886 : Phys.check 8 72 sn3886=true := by
  have ks : children sn3886=[sn3887,sn3888,sn3889,sn3892] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3887,n3888,n3889,n3892]

def sn3878 : State := ⟨0,6,7,1,[⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3878 : Phys.check 8 73 sn3878=true := by
  have ks : children sn3878=[sn3879,sn3886] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3879,n3886]

def sn3895 : State := ⟨0,8,8,1,[⟨0,0,8⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3895 : Phys.check 8 71 sn3895=true := by
  decide +kernel

def sn3896 : State := ⟨1,9,8,0,[⟨0,0,8⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3896 : Phys.check 8 71 sn3896=true := by
  decide +kernel

def sn3894 : State := ⟨0,8,8,0,[⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3894 : Phys.check 8 72 sn3894=true := by
  have ks : children sn3894=[sn3895,sn3896] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3895,n3896]

def sn3898 : State := ⟨1,9,10,0,[⟨2,0,(-8)⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3898 : Phys.check 8 71 sn3898=true := by
  decide +kernel

def sn3899 : State := ⟨3,9,10,0,[⟨2,0,(-8)⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3899 : Phys.check 8 71 sn3899=true := by
  decide +kernel

def sn3901 : State := ⟨2,10,13,0,[⟨3,0,(-17)⟩,⟨2,0,(-8)⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3901 : Phys.check 8 70 sn3901=true := by
  decide +kernel

def sn3902 : State := ⟨4,10,13,0,[⟨3,0,(-17)⟩,⟨2,0,(-8)⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3902 : Phys.check 8 70 sn3902=true := by
  decide +kernel

def sn3900 : State := ⟨3,9,10,0,[⟨2,0,(-8)⟩,⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3900 : Phys.check 8 71 sn3900=true := by
  have ks : children sn3900=[sn3901,sn3902] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3901,n3902]

def sn3897 : State := ⟨2,8,8,0,[⟨1,0,0⟩,⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3897 : Phys.check 8 72 sn3897=true := by
  have ks : children sn3897=[sn3898,sn3899,sn3900] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3898,n3899,n3900]

def sn3893 : State := ⟨1,7,7,0,[⟨0,0,7⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3893 : Phys.check 8 73 sn3893=true := by
  have ks : children sn3893=[sn3894,sn3897] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3894,n3897]

def sn3877 : State := ⟨0,6,7,0,[⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3877 : Phys.check 8 74 sn3877=true := by
  have ks : children sn3877=[sn3878,sn3893] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3878,n3893]

def sn3907 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3907 : Phys.check 8 70 sn3907=true := by
  decide +kernel

def sn3909 : State := ⟨0,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3909 : Phys.check 8 69 sn3909=true := by
  decide +kernel

def sn3910 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3910 : Phys.check 8 69 sn3910=true := by
  decide +kernel

def sn3911 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n3911 : Phys.check 8 69 sn3911=true := by
  decide +kernel

def sn3912 : State := ⟨2,10,11,1,[⟨1,1,1⟩,⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,11⟩],5⟩
theorem n3912 : Phys.check 8 69 sn3912=true := by
  decide +kernel

def sn3908 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3908 : Phys.check 8 70 sn3908=true := by
  have ks : children sn3908=[sn3909,sn3910,sn3911,sn3912] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3909,n3910,n3911,n3912]

def sn3906 : State := ⟨0,8,10,1,[⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3906 : Phys.check 8 71 sn3906=true := by
  have ks : children sn3906=[sn3907,sn3908] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3907,n3908]

def sn3913 : State := ⟨1,9,10,0,[⟨0,0,10⟩,⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3913 : Phys.check 8 71 sn3913=true := by
  decide +kernel

def sn3905 : State := ⟨0,8,10,0,[⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3905 : Phys.check 8 72 sn3905=true := by
  have ks : children sn3905=[sn3906,sn3913] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3906,n3913]

def sn3914 : State := ⟨2,8,10,0,[⟨1,0,2⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3914 : Phys.check 8 72 sn3914=true := by
  decide +kernel

def sn3904 : State := ⟨1,7,9,0,[⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3904 : Phys.check 8 73 sn3904=true := by
  have ks : children sn3904=[sn3905,sn3914] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3905,n3914]

def sn3916 : State := ⟨2,8,12,0,[⟨3,0,(-12)⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3916 : Phys.check 8 72 sn3916=true := by
  decide +kernel

def sn3917 : State := ⟨4,8,12,0,[⟨3,0,(-12)⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3917 : Phys.check 8 72 sn3917=true := by
  decide +kernel

def sn3919 : State := ⟨3,9,16,0,[⟨4,0,(-20)⟩,⟨3,0,(-12)⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3919 : Phys.check 8 71 sn3919=true := by
  decide +kernel

def sn3920 : State := ⟨5,9,16,0,[⟨4,0,(-20)⟩,⟨3,0,(-12)⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3920 : Phys.check 8 71 sn3920=true := by
  decide +kernel

def sn3918 : State := ⟨4,8,12,0,[⟨3,0,(-12)⟩,⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3918 : Phys.check 8 72 sn3918=true := by
  have ks : children sn3918=[sn3919,sn3920] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3919,n3920]

def sn3915 : State := ⟨3,7,9,0,[⟨2,0,(-5)⟩,⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3915 : Phys.check 8 73 sn3915=true := by
  have ks : children sn3915=[sn3916,sn3917,sn3918] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3916,n3917,n3918]

def sn3903 : State := ⟨2,6,7,0,[⟨1,0,1⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3903 : Phys.check 8 74 sn3903=true := by
  have ks : children sn3903=[sn3904,sn3915] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3904,n3915]

def sn3876 : State := ⟨1,5,6,0,[⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3876 : Phys.check 8 75 sn3876=true := by
  have ks : children sn3876=[sn3877,sn3903] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3877,n3903]

def sn3925 : State := ⟨0,8,12,1,[⟨0,0,12⟩,⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3925 : Phys.check 8 71 sn3925=true := by
  decide +kernel

def sn3926 : State := ⟨1,9,12,0,[⟨0,0,12⟩,⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3926 : Phys.check 8 71 sn3926=true := by
  decide +kernel

def sn3924 : State := ⟨0,8,12,0,[⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3924 : Phys.check 8 72 sn3924=true := by
  have ks : children sn3924=[sn3925,sn3926] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3925,n3926]

def sn3927 : State := ⟨2,8,12,0,[⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3927 : Phys.check 8 72 sn3927=true := by
  decide +kernel

def sn3923 : State := ⟨1,7,11,0,[⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3923 : Phys.check 8 73 sn3923=true := by
  have ks : children sn3923=[sn3924,sn3927] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3924,n3927]

def sn3928 : State := ⟨3,7,11,0,[⟨2,0,(-3)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3928 : Phys.check 8 73 sn3928=true := by
  decide +kernel

def sn3922 : State := ⟨2,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3922 : Phys.check 8 74 sn3922=true := by
  have ks : children sn3922=[sn3923,sn3928] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3923,n3928]

def sn3929 : State := ⟨4,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3929 : Phys.check 8 74 sn3929=true := by
  decide +kernel

def sn3935 : State := ⟨0,10,19,1,[⟨0,0,19⟩,⟨1,0,9⟩,⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3935 : Phys.check 8 69 sn3935=true := by
  decide +kernel

def sn3936 : State := ⟨1,11,19,0,[⟨0,0,19⟩,⟨1,0,9⟩,⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3936 : Phys.check 8 69 sn3936=true := by
  decide +kernel

def sn3934 : State := ⟨0,10,19,0,[⟨1,0,9⟩,⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3934 : Phys.check 8 70 sn3934=true := by
  have ks : children sn3934=[sn3935,sn3936] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3935,n3936]

def sn3937 : State := ⟨2,10,19,0,[⟨1,0,9⟩,⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3937 : Phys.check 8 70 sn3937=true := by
  decide +kernel

def sn3933 : State := ⟨1,9,18,0,[⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3933 : Phys.check 8 71 sn3933=true := by
  have ks : children sn3933=[sn3934,sn3937] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3934,n3937]

def sn3938 : State := ⟨3,9,18,0,[⟨2,0,0⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3938 : Phys.check 8 71 sn3938=true := by
  decide +kernel

def sn3932 : State := ⟨2,8,16,0,[⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3932 : Phys.check 8 72 sn3932=true := by
  have ks : children sn3932=[sn3933,sn3938] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3933,n3938]

def sn3940 : State := ⟨3,9,20,0,[⟨4,0,(-16)⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3940 : Phys.check 8 71 sn3940=true := by
  decide +kernel

def sn3941 : State := ⟨5,9,20,0,[⟨4,0,(-16)⟩,⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3941 : Phys.check 8 71 sn3941=true := by
  decide +kernel

def sn3939 : State := ⟨4,8,16,0,[⟨3,0,(-8)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3939 : Phys.check 8 72 sn3939=true := by
  have ks : children sn3939=[sn3940,sn3941] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3940,n3941]

def sn3931 : State := ⟨3,7,13,0,[⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3931 : Phys.check 8 73 sn3931=true := by
  have ks : children sn3931=[sn3932,sn3939] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3932,n3939]

def sn3943 : State := ⟨4,8,18,0,[⟨5,0,(-22)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3943 : Phys.check 8 72 sn3943=true := by
  decide +kernel

def sn3944 : State := ⟨6,8,18,0,[⟨5,0,(-22)⟩,⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3944 : Phys.check 8 72 sn3944=true := by
  decide +kernel

def sn3942 : State := ⟨5,7,13,0,[⟨4,0,(-15)⟩,⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3942 : Phys.check 8 73 sn3942=true := by
  have ks : children sn3942=[sn3943,sn3944] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3943,n3944]

def sn3930 : State := ⟨4,6,9,0,[⟨3,0,(-9)⟩,⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3930 : Phys.check 8 74 sn3930=true := by
  have ks : children sn3930=[sn3931,sn3942] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3931,n3942]

def sn3921 : State := ⟨3,5,6,0,[⟨2,0,(-4)⟩,⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3921 : Phys.check 8 75 sn3921=true := by
  have ks : children sn3921=[sn3922,sn3929,sn3930] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3922,n3929,n3930]

def sn3875 : State := ⟨2,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3875 : Phys.check 8 76 sn3875=true := by
  have ks : children sn3875=[sn3876,sn3921] := rfl
  apply Phys.branchCertificate (f:=75) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3876,n3921]

def sn3951 : State := ⟨0,6,9,3,[⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3951 : Phys.check 8 71 sn3951=true := by
  decide +kernel

def sn3953 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3953 : Phys.check 8 70 sn3953=true := by
  decide +kernel

def sn3954 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3954 : Phys.check 8 70 sn3954=true := by
  decide +kernel

def sn3955 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n3955 : Phys.check 8 70 sn3955=true := by
  decide +kernel

def sn3956 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩],5⟩
theorem n3956 : Phys.check 8 70 sn3956=true := by
  decide +kernel

def sn3952 : State := ⟨1,7,9,2,[⟨0,2,9⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3952 : Phys.check 8 71 sn3952=true := by
  have ks : children sn3952=[sn3953,sn3954,sn3955,sn3956] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3953,n3954,n3955,n3956]

def sn3950 : State := ⟨0,6,9,2,[⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3950 : Phys.check 8 72 sn3950=true := by
  have ks : children sn3950=[sn3951,sn3952] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3951,n3952]

def sn3959 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3959 : Phys.check 8 70 sn3959=true := by
  decide +kernel

def sn3960 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3960 : Phys.check 8 70 sn3960=true := by
  decide +kernel

def sn3958 : State := ⟨0,8,10,1,[⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3958 : Phys.check 8 71 sn3958=true := by
  have ks : children sn3958=[sn3959,sn3960] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3959,n3960]

def sn3961 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3961 : Phys.check 8 71 sn3961=true := by
  decide +kernel

def sn3962 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n3962 : Phys.check 8 71 sn3962=true := by
  decide +kernel

def sn3963 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,10⟩],4⟩
theorem n3963 : Phys.check 8 71 sn3963=true := by
  decide +kernel

def sn3957 : State := ⟨1,7,9,1,[⟨0,1,9⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3957 : Phys.check 8 72 sn3957=true := by
  have ks : children sn3957=[sn3958,sn3961,sn3962,sn3963] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3958,n3961,n3962,n3963]

def sn3949 : State := ⟨0,6,9,1,[⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3949 : Phys.check 8 73 sn3949=true := by
  have ks : children sn3949=[sn3950,sn3957] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3950,n3957]

def sn3967 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],6⟩
theorem n3967 : Phys.check 8 70 sn3967=true := by
  decide +kernel

def sn3968 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨0,0,10⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3968 : Phys.check 8 70 sn3968=true := by
  decide +kernel

def sn3966 : State := ⟨0,8,10,1,[⟨0,0,10⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3966 : Phys.check 8 71 sn3966=true := by
  have ks : children sn3966=[sn3967,sn3968] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3967,n3968]

def sn3969 : State := ⟨1,9,10,0,[⟨0,0,10⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3969 : Phys.check 8 71 sn3969=true := by
  decide +kernel

def sn3965 : State := ⟨0,8,10,0,[⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3965 : Phys.check 8 72 sn3965=true := by
  have ks : children sn3965=[sn3966,sn3969] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3966,n3969]

def sn3971 : State := ⟨1,9,12,0,[⟨2,0,(-6)⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3971 : Phys.check 8 71 sn3971=true := by
  decide +kernel

def sn3972 : State := ⟨3,9,12,0,[⟨2,0,(-6)⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3972 : Phys.check 8 71 sn3972=true := by
  decide +kernel

def sn3974 : State := ⟨2,10,15,0,[⟨3,0,(-15)⟩,⟨2,0,(-6)⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3974 : Phys.check 8 70 sn3974=true := by
  decide +kernel

def sn3975 : State := ⟨4,10,15,0,[⟨3,0,(-15)⟩,⟨2,0,(-6)⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3975 : Phys.check 8 70 sn3975=true := by
  decide +kernel

def sn3973 : State := ⟨3,9,12,0,[⟨2,0,(-6)⟩,⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3973 : Phys.check 8 71 sn3973=true := by
  have ks : children sn3973=[sn3974,sn3975] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3974,n3975]

def sn3970 : State := ⟨2,8,10,0,[⟨1,0,2⟩,⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3970 : Phys.check 8 72 sn3970=true := by
  have ks : children sn3970=[sn3971,sn3972,sn3973] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3971,n3972,n3973]

def sn3964 : State := ⟨1,7,9,0,[⟨0,0,9⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3964 : Phys.check 8 73 sn3964=true := by
  have ks : children sn3964=[sn3965,sn3970] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3965,n3970]

def sn3948 : State := ⟨0,6,9,0,[⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3948 : Phys.check 8 74 sn3948=true := by
  have ks : children sn3948=[sn3949,sn3964] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3949,n3964]

def sn3979 : State := ⟨0,8,12,1,[⟨0,0,12⟩,⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3979 : Phys.check 8 71 sn3979=true := by
  decide +kernel

def sn3980 : State := ⟨1,9,12,0,[⟨0,0,12⟩,⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3980 : Phys.check 8 71 sn3980=true := by
  decide +kernel

def sn3978 : State := ⟨0,8,12,0,[⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3978 : Phys.check 8 72 sn3978=true := by
  have ks : children sn3978=[sn3979,sn3980] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3979,n3980]

def sn3981 : State := ⟨2,8,12,0,[⟨1,0,4⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3981 : Phys.check 8 72 sn3981=true := by
  decide +kernel

def sn3977 : State := ⟨1,7,11,0,[⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3977 : Phys.check 8 73 sn3977=true := by
  have ks : children sn3977=[sn3978,sn3981] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3978,n3981]

def sn3983 : State := ⟨2,8,14,0,[⟨3,0,(-10)⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3983 : Phys.check 8 72 sn3983=true := by
  decide +kernel

def sn3984 : State := ⟨4,8,14,0,[⟨3,0,(-10)⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3984 : Phys.check 8 72 sn3984=true := by
  decide +kernel

def sn3986 : State := ⟨3,9,18,0,[⟨4,0,(-18)⟩,⟨3,0,(-10)⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3986 : Phys.check 8 71 sn3986=true := by
  decide +kernel

def sn3987 : State := ⟨5,9,18,0,[⟨4,0,(-18)⟩,⟨3,0,(-10)⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3987 : Phys.check 8 71 sn3987=true := by
  decide +kernel

def sn3985 : State := ⟨4,8,14,0,[⟨3,0,(-10)⟩,⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3985 : Phys.check 8 72 sn3985=true := by
  have ks : children sn3985=[sn3986,sn3987] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3986,n3987]

def sn3982 : State := ⟨3,7,11,0,[⟨2,0,(-3)⟩,⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3982 : Phys.check 8 73 sn3982=true := by
  have ks : children sn3982=[sn3983,sn3984,sn3985] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3983,n3984,n3985]

def sn3976 : State := ⟨2,6,9,0,[⟨1,0,3⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3976 : Phys.check 8 74 sn3976=true := by
  have ks : children sn3976=[sn3977,sn3982] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3977,n3982]

def sn3947 : State := ⟨1,5,8,0,[⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3947 : Phys.check 8 75 sn3947=true := by
  have ks : children sn3947=[sn3948,sn3976] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3948,n3976]

def sn3992 : State := ⟨0,8,14,1,[⟨0,0,14⟩,⟨1,0,6⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3992 : Phys.check 8 71 sn3992=true := by
  decide +kernel

def sn3993 : State := ⟨1,9,14,0,[⟨0,0,14⟩,⟨1,0,6⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3993 : Phys.check 8 71 sn3993=true := by
  decide +kernel

def sn3991 : State := ⟨0,8,14,0,[⟨1,0,6⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3991 : Phys.check 8 72 sn3991=true := by
  have ks : children sn3991=[sn3992,sn3993] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3992,n3993]

def sn3994 : State := ⟨2,8,14,0,[⟨1,0,6⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3994 : Phys.check 8 72 sn3994=true := by
  decide +kernel

def sn3990 : State := ⟨1,7,13,0,[⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3990 : Phys.check 8 73 sn3990=true := by
  have ks : children sn3990=[sn3991,sn3994] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3991,n3994]

def sn3996 : State := ⟨2,8,16,0,[⟨3,0,(-8)⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3996 : Phys.check 8 72 sn3996=true := by
  decide +kernel

def sn3997 : State := ⟨4,8,16,0,[⟨3,0,(-8)⟩,⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n3997 : Phys.check 8 72 sn3997=true := by
  decide +kernel

def sn3995 : State := ⟨3,7,13,0,[⟨2,0,(-1)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3995 : Phys.check 8 73 sn3995=true := by
  have ks : children sn3995=[sn3996,sn3997] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3996,n3997]

def sn3989 : State := ⟨2,6,11,0,[⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3989 : Phys.check 8 74 sn3989=true := by
  have ks : children sn3989=[sn3990,sn3995] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3990,n3995]

def sn3999 : State := ⟨3,7,15,0,[⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3999 : Phys.check 8 73 sn3999=true := by
  decide +kernel

def sn4000 : State := ⟨5,7,15,0,[⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4000 : Phys.check 8 73 sn4000=true := by
  decide +kernel

def sn4003 : State := ⟨3,9,24,0,[⟨4,0,(-12)⟩,⟨5,0,(-20)⟩,⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4003 : Phys.check 8 71 sn4003=true := by
  decide +kernel

def sn4004 : State := ⟨5,9,24,0,[⟨4,0,(-12)⟩,⟨5,0,(-20)⟩,⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4004 : Phys.check 8 71 sn4004=true := by
  decide +kernel

def sn4002 : State := ⟨4,8,20,0,[⟨5,0,(-20)⟩,⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4002 : Phys.check 8 72 sn4002=true := by
  have ks : children sn4002=[sn4003,sn4004] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4003,n4004]

def sn4005 : State := ⟨6,8,20,0,[⟨5,0,(-20)⟩,⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4005 : Phys.check 8 72 sn4005=true := by
  decide +kernel

def sn4001 : State := ⟨5,7,15,0,[⟨4,0,(-13)⟩,⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4001 : Phys.check 8 73 sn4001=true := by
  have ks : children sn4001=[sn4002,sn4005] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4002,n4005]

def sn3998 : State := ⟨4,6,11,0,[⟨3,0,(-7)⟩,⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n3998 : Phys.check 8 74 sn3998=true := by
  have ks : children sn3998=[sn3999,sn4000,sn4001] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3999,n4000,n4001]

def sn3988 : State := ⟨3,5,8,0,[⟨2,0,(-2)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n3988 : Phys.check 8 75 sn3988=true := by
  have ks : children sn3988=[sn3989,sn3998] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3989,n3998]

def sn3946 : State := ⟨2,4,6,0,[⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3946 : Phys.check 8 76 sn3946=true := by
  have ks : children sn3946=[sn3947,sn3988] := rfl
  apply Phys.branchCertificate (f:=75) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3947,n3988]

def sn4011 : State := ⟨0,8,16,1,[⟨0,0,16⟩,⟨1,0,8⟩,⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4011 : Phys.check 8 71 sn4011=true := by
  decide +kernel

def sn4012 : State := ⟨1,9,16,0,[⟨0,0,16⟩,⟨1,0,8⟩,⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4012 : Phys.check 8 71 sn4012=true := by
  decide +kernel

def sn4010 : State := ⟨0,8,16,0,[⟨1,0,8⟩,⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4010 : Phys.check 8 72 sn4010=true := by
  have ks : children sn4010=[sn4011,sn4012] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4011,n4012]

def sn4013 : State := ⟨2,8,16,0,[⟨1,0,8⟩,⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4013 : Phys.check 8 72 sn4013=true := by
  decide +kernel

def sn4009 : State := ⟨1,7,15,0,[⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n4009 : Phys.check 8 73 sn4009=true := by
  have ks : children sn4009=[sn4010,sn4013] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4010,n4013]

def sn4014 : State := ⟨3,7,15,0,[⟨2,0,1⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4014 : Phys.check 8 73 sn4014=true := by
  decide +kernel

def sn4008 : State := ⟨2,6,13,0,[⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n4008 : Phys.check 8 74 sn4008=true := by
  have ks : children sn4008=[sn4009,sn4014] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4009,n4014]

def sn4016 : State := ⟨3,7,17,0,[⟨4,0,(-11)⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4016 : Phys.check 8 73 sn4016=true := by
  decide +kernel

def sn4017 : State := ⟨5,7,17,0,[⟨4,0,(-11)⟩,⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4017 : Phys.check 8 73 sn4017=true := by
  decide +kernel

def sn4015 : State := ⟨4,6,13,0,[⟨3,0,(-5)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4015 : Phys.check 8 74 sn4015=true := by
  have ks : children sn4015=[sn4016,sn4017] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4016,n4017]

def sn4007 : State := ⟨3,5,10,0,[⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n4007 : Phys.check 8 75 sn4007=true := by
  have ks : children sn4007=[sn4008,sn4015] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4008,n4015]

def sn4019 : State := ⟨4,6,15,0,[⟨5,0,(-15)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4019 : Phys.check 8 74 sn4019=true := by
  decide +kernel

def sn4020 : State := ⟨6,6,15,0,[⟨5,0,(-15)⟩,⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],5⟩
theorem n4020 : Phys.check 8 74 sn4020=true := by
  decide +kernel

def sn4018 : State := ⟨5,5,10,0,[⟨4,0,(-10)⟩,⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],4⟩
theorem n4018 : Phys.check 8 75 sn4018=true := by
  have ks : children sn4018=[sn4019,sn4020] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4019,n4020]

def sn4006 : State := ⟨4,4,6,0,[⟨3,0,(-6)⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n4006 : Phys.check 8 76 sn4006=true := by
  have ks : children sn4006=[sn4007,sn4018] := rfl
  apply Phys.branchCertificate (f:=75) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4007,n4018]

def sn3945 : State := ⟨3,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n3945 : Phys.check 8 77 sn3945=true := by
  have ks : children sn3945=[sn3946,sn4006] := rfl
  apply Phys.branchCertificate (f:=76) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3946,n4006]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_25 :
    RecamanExcursionBand.Phys.check 8 76 (⟨2,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 77 (⟨3,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n3875,RecamanExcursionBand.Cert8.n3945⟩
