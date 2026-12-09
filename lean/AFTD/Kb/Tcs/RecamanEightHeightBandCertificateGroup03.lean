import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_03

Topic: combinatorics   Node: ed118b9662a4

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, floor excursion, ordinary rise, descent, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn367 : State := ⟨0,4,2,4,[⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n367 : Phys.check 8 72 sn367=true := by
  decide +kernel

def sn369 : State := ⟨0,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n369 : Phys.check 8 71 sn369=true := by
  decide +kernel

def sn370 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n370 : Phys.check 8 71 sn370=true := by
  decide +kernel

def sn371 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n371 : Phys.check 8 71 sn371=true := by
  decide +kernel

def sn372 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩],5⟩
theorem n372 : Phys.check 8 71 sn372=true := by
  decide +kernel

def sn373 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,3⟩],5⟩
theorem n373 : Phys.check 8 71 sn373=true := by
  decide +kernel

def sn374 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,3⟩],5⟩
theorem n374 : Phys.check 8 71 sn374=true := by
  decide +kernel

def sn375 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,3⟩],5⟩
theorem n375 : Phys.check 8 71 sn375=true := by
  decide +kernel

def sn368 : State := ⟨1,5,2,3,[⟨0,3,2⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n368 : Phys.check 8 72 sn368=true := by
  have ks : children sn368=[sn369,sn370,sn371,sn372,sn373,sn374,sn375] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n369,n370,n371,n372,n373,n374,n375]

def sn366 : State := ⟨0,4,2,3,[⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n366 : Phys.check 8 73 sn366=true := by
  have ks : children sn366=[sn367,sn368] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n367,n368]

def sn378 : State := ⟨0,6,3,3,[⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n378 : Phys.check 8 71 sn378=true := by
  decide +kernel

def sn380 : State := ⟨0,8,4,2,[⟨1,2,(-4)⟩,⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n380 : Phys.check 8 70 sn380=true := by
  decide +kernel

def sn381 : State := ⟨2,8,4,2,[⟨1,2,(-4)⟩,⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n381 : Phys.check 8 70 sn381=true := by
  decide +kernel

def sn382 : State := ⟨2,8,4,2,[⟨1,2,(-4)⟩,⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],5⟩
theorem n382 : Phys.check 8 70 sn382=true := by
  decide +kernel

def sn383 : State := ⟨2,8,4,2,[⟨1,2,(-4)⟩,⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩],5⟩
theorem n383 : Phys.check 8 70 sn383=true := by
  decide +kernel

def sn379 : State := ⟨1,7,3,2,[⟨0,2,3⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n379 : Phys.check 8 71 sn379=true := by
  have ks : children sn379=[sn380,sn381,sn382,sn383] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n380,n381,n382,n383]

def sn377 : State := ⟨0,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n377 : Phys.check 8 72 sn377=true := by
  have ks : children sn377=[sn378,sn379] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n378,n379]

def sn385 : State := ⟨1,7,5,2,[⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n385 : Phys.check 8 71 sn385=true := by
  decide +kernel

def sn386 : State := ⟨3,7,5,2,[⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n386 : Phys.check 8 71 sn386=true := by
  decide +kernel

def sn389 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨3,2,(-16)⟩,⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n389 : Phys.check 8 69 sn389=true := by
  decide +kernel

def sn390 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨3,2,(-16)⟩,⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n390 : Phys.check 8 69 sn390=true := by
  decide +kernel

def sn388 : State := ⟨2,8,8,2,[⟨3,2,(-16)⟩,⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n388 : Phys.check 8 70 sn388=true := by
  have ks : children sn388=[sn389,sn390] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n389,n390]

def sn391 : State := ⟨4,8,8,2,[⟨3,2,(-16)⟩,⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n391 : Phys.check 8 70 sn391=true := by
  decide +kernel

def sn387 : State := ⟨3,7,5,2,[⟨2,2,(-9)⟩,⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n387 : Phys.check 8 71 sn387=true := by
  have ks : children sn387=[sn388,sn391] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n388,n391]

def sn384 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n384 : Phys.check 8 72 sn384=true := by
  have ks : children sn384=[sn385,sn386,sn387] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n385,n386,n387]

def sn392 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,3⟩],4⟩
theorem n392 : Phys.check 8 72 sn392=true := by
  decide +kernel

def sn393 : State := ⟨2,6,3,2,[⟨1,2,(-3)⟩,⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,3⟩],4⟩
theorem n393 : Phys.check 8 72 sn393=true := by
  decide +kernel

def sn376 : State := ⟨1,5,2,2,[⟨0,2,2⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n376 : Phys.check 8 73 sn376=true := by
  have ks : children sn376=[sn377,sn384,sn392,sn393] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n377,n384,n392,n393]

def sn365 : State := ⟨0,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n365 : Phys.check 8 74 sn365=true := by
  have ks : children sn365=[sn366,sn376] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n366,n376]

def sn396 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n396 : Phys.check 8 72 sn396=true := by
  decide +kernel

def sn397 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n397 : Phys.check 8 72 sn397=true := by
  decide +kernel

def sn398 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩],4⟩
theorem n398 : Phys.check 8 72 sn398=true := by
  decide +kernel

def sn399 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n399 : Phys.check 8 72 sn399=true := by
  decide +kernel

def sn395 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n395 : Phys.check 8 73 sn395=true := by
  have ks : children sn395=[sn396,sn397,sn398,sn399] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n396,n397,n398,n399]

def sn401 : State := ⟨2,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n401 : Phys.check 8 72 sn401=true := by
  decide +kernel

def sn402 : State := ⟨4,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n402 : Phys.check 8 72 sn402=true := by
  decide +kernel

def sn400 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n400 : Phys.check 8 73 sn400=true := by
  have ks : children sn400=[sn401,sn402] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n401,n402]

def sn408 : State := ⟨0,8,10,4,[⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],7⟩
theorem n408 : Phys.check 8 68 sn408=true := by
  decide +kernel

def sn410 : State := ⟨0,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],7⟩
theorem n410 : Phys.check 8 67 sn410=true := by
  decide +kernel

def sn411 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],7⟩
theorem n411 : Phys.check 8 67 sn411=true := by
  decide +kernel

def sn412 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n412 : Phys.check 8 67 sn412=true := by
  decide +kernel

def sn413 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,10⟩],6⟩
theorem n413 : Phys.check 8 67 sn413=true := by
  decide +kernel

def sn414 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,11⟩],6⟩
theorem n414 : Phys.check 8 67 sn414=true := by
  decide +kernel

def sn415 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,11⟩],6⟩
theorem n415 : Phys.check 8 67 sn415=true := by
  decide +kernel

def sn416 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,11⟩],6⟩
theorem n416 : Phys.check 8 67 sn416=true := by
  decide +kernel

def sn409 : State := ⟨1,9,10,3,[⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n409 : Phys.check 8 68 sn409=true := by
  have ks : children sn409=[sn410,sn411,sn412,sn413,sn414,sn415,sn416] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n410,n411,n412,n413,n414,n415,n416]

def sn407 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n407 : Phys.check 8 69 sn407=true := by
  have ks : children sn407=[sn408,sn409] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n408,n409]

def sn418 : State := ⟨0,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n418 : Phys.check 8 68 sn418=true := by
  decide +kernel

def sn419 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n419 : Phys.check 8 68 sn419=true := by
  decide +kernel

def sn420 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,11⟩],5⟩
theorem n420 : Phys.check 8 68 sn420=true := by
  decide +kernel

def sn421 : State := ⟨2,10,11,2,[⟨1,2,1⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,11⟩],5⟩
theorem n421 : Phys.check 8 68 sn421=true := by
  decide +kernel

def sn417 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n417 : Phys.check 8 69 sn417=true := by
  have ks : children sn417=[sn418,sn419,sn420,sn421] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n418,n419,n420,n421]

def sn406 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n406 : Phys.check 8 70 sn406=true := by
  have ks : children sn406=[sn407,sn417] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n407,n417]

def sn423 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n423 : Phys.check 8 69 sn423=true := by
  decide +kernel

def sn424 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n424 : Phys.check 8 69 sn424=true := by
  decide +kernel

def sn422 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n422 : Phys.check 8 70 sn422=true := by
  have ks : children sn422=[sn423,sn424] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n423,n424]

def sn427 : State := ⟨0,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n427 : Phys.check 8 68 sn427=true := by
  decide +kernel

def sn428 : State := ⟨2,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n428 : Phys.check 8 68 sn428=true := by
  decide +kernel

def sn429 : State := ⟨2,10,13,2,[⟨1,2,3⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,13⟩,⟨0,1,2,10⟩],4⟩
theorem n429 : Phys.check 8 68 sn429=true := by
  decide +kernel

def sn426 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],4⟩
theorem n426 : Phys.check 8 69 sn426=true := by
  have ks : children sn426=[sn427,sn428,sn429] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n427,n428,n429]

def sn431 : State := ⟨2,10,15,2,[⟨3,2,(-15)⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n431 : Phys.check 8 68 sn431=true := by
  decide +kernel

def sn432 : State := ⟨4,10,15,2,[⟨3,2,(-15)⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],6⟩
theorem n432 : Phys.check 8 68 sn432=true := by
  decide +kernel

def sn433 : State := ⟨4,10,15,2,[⟨3,2,(-15)⟩,⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n433 : Phys.check 8 68 sn433=true := by
  decide +kernel

def sn430 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],5⟩
theorem n430 : Phys.check 8 69 sn430=true := by
  have ks : children sn430=[sn431,sn432,sn433] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n431,n432,n433]

def sn425 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,10⟩],4⟩
theorem n425 : Phys.check 8 70 sn425=true := by
  have ks : children sn425=[sn426,sn430] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n426,n430]

def sn435 : State := ⟨1,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩],4⟩
theorem n435 : Phys.check 8 69 sn435=true := by
  decide +kernel

def sn436 : State := ⟨3,9,12,2,[⟨2,2,(-6)⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩],5⟩
theorem n436 : Phys.check 8 69 sn436=true := by
  decide +kernel

def sn434 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,10⟩],4⟩
theorem n434 : Phys.check 8 70 sn434=true := by
  have ks : children sn434=[sn435,sn436] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n435,n436]

def sn405 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n405 : Phys.check 8 71 sn405=true := by
  have ks : children sn405=[sn406,sn422,sn425,sn434] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n406,n422,n425,n434]

def sn439 : State := ⟨1,9,14,2,[⟨2,2,(-4)⟩,⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n439 : Phys.check 8 69 sn439=true := by
  decide +kernel

def sn440 : State := ⟨3,9,14,2,[⟨2,2,(-4)⟩,⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n440 : Phys.check 8 69 sn440=true := by
  decide +kernel

def sn438 : State := ⟨2,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n438 : Phys.check 8 70 sn438=true := by
  have ks : children sn438=[sn439,sn440] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n439,n440]

def sn441 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n441 : Phys.check 8 70 sn441=true := by
  decide +kernel

def sn437 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n437 : Phys.check 8 71 sn437=true := by
  have ks : children sn437=[sn438,sn441] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n438,n441]

def sn404 : State := ⟨2,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n404 : Phys.check 8 72 sn404=true := by
  have ks : children sn404=[sn405,sn437] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n405,n437]

def sn445 : State := ⟨1,9,16,2,[⟨2,2,(-2)⟩,⟨3,2,(-10)⟩,⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n445 : Phys.check 8 69 sn445=true := by
  decide +kernel

def sn446 : State := ⟨3,9,16,2,[⟨2,2,(-2)⟩,⟨3,2,(-10)⟩,⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n446 : Phys.check 8 69 sn446=true := by
  decide +kernel

def sn444 : State := ⟨2,8,14,2,[⟨3,2,(-10)⟩,⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n444 : Phys.check 8 70 sn444=true := by
  have ks : children sn444=[sn445,sn446] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n445,n446]

def sn447 : State := ⟨4,8,14,2,[⟨3,2,(-10)⟩,⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n447 : Phys.check 8 70 sn447=true := by
  decide +kernel

def sn443 : State := ⟨3,7,11,2,[⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n443 : Phys.check 8 71 sn443=true := by
  have ks : children sn443=[sn444,sn447] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n444,n447]

def sn448 : State := ⟨5,7,11,2,[⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n448 : Phys.check 8 71 sn448=true := by
  decide +kernel

def sn442 : State := ⟨4,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n442 : Phys.check 8 72 sn442=true := by
  have ks : children sn442=[sn443,sn448] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n443,n448]

def sn403 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n403 : Phys.check 8 73 sn403=true := by
  have ks : children sn403=[sn404,sn442] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n404,n442]

def sn394 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n394 : Phys.check 8 74 sn394=true := by
  have ks : children sn394=[sn395,sn400,sn403] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n395,n400,n403]

def sn449 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩],3⟩
theorem n449 : Phys.check 8 74 sn449=true := by
  decide +kernel

def sn454 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],6⟩
theorem n454 : Phys.check 8 70 sn454=true := by
  decide +kernel

def sn455 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n455 : Phys.check 8 70 sn455=true := by
  decide +kernel

def sn453 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n453 : Phys.check 8 71 sn453=true := by
  have ks : children sn453=[sn454,sn455] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n454,n455]

def sn456 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n456 : Phys.check 8 71 sn456=true := by
  decide +kernel

def sn452 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n452 : Phys.check 8 72 sn452=true := by
  have ks : children sn452=[sn453,sn456] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n453,n456]

def sn457 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n457 : Phys.check 8 72 sn457=true := by
  decide +kernel

def sn451 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n451 : Phys.check 8 73 sn451=true := by
  have ks : children sn451=[sn452,sn457] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n452,n457]

def sn458 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n458 : Phys.check 8 73 sn458=true := by
  decide +kernel

def sn464 : State := ⟨0,8,10,4,[⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],6⟩
theorem n464 : Phys.check 8 68 sn464=true := by
  decide +kernel

def sn466 : State := ⟨0,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],6⟩
theorem n466 : Phys.check 8 67 sn466=true := by
  decide +kernel

def sn467 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],6⟩
theorem n467 : Phys.check 8 67 sn467=true := by
  decide +kernel

def sn468 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,2,2⟩],5⟩
theorem n468 : Phys.check 8 67 sn468=true := by
  decide +kernel

def sn469 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,10⟩,⟨0,0,2,2⟩],5⟩
theorem n469 : Phys.check 8 67 sn469=true := by
  decide +kernel

def sn470 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,11⟩,⟨0,0,2,2⟩],5⟩
theorem n470 : Phys.check 8 67 sn470=true := by
  decide +kernel

def sn471 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,11⟩,⟨0,0,2,2⟩],5⟩
theorem n471 : Phys.check 8 67 sn471=true := by
  decide +kernel

def sn472 : State := ⟨2,10,11,3,[⟨1,3,1⟩,⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,11⟩,⟨0,0,2,2⟩],5⟩
theorem n472 : Phys.check 8 67 sn472=true := by
  decide +kernel

def sn465 : State := ⟨1,9,10,3,[⟨0,3,10⟩,⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n465 : Phys.check 8 68 sn465=true := by
  have ks : children sn465=[sn466,sn467,sn468,sn469,sn470,sn471,sn472] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n466,n467,n468,n469,n470,n471,n472]

def sn463 : State := ⟨0,8,10,3,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n463 : Phys.check 8 69 sn463=true := by
  have ks : children sn463=[sn464,sn465] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n464,n465]

def sn473 : State := ⟨1,9,10,2,[⟨0,2,10⟩,⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n473 : Phys.check 8 69 sn473=true := by
  decide +kernel

def sn462 : State := ⟨0,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n462 : Phys.check 8 70 sn462=true := by
  have ks : children sn462=[sn463,sn473] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n463,n473]

def sn474 : State := ⟨2,8,10,2,[⟨1,2,2⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n474 : Phys.check 8 70 sn474=true := by
  decide +kernel

def sn461 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n461 : Phys.check 8 71 sn461=true := by
  have ks : children sn461=[sn462,sn474] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n462,n474]

def sn476 : State := ⟨2,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n476 : Phys.check 8 70 sn476=true := by
  decide +kernel

def sn477 : State := ⟨4,8,12,2,[⟨3,2,(-12)⟩,⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n477 : Phys.check 8 70 sn477=true := by
  decide +kernel

def sn475 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n475 : Phys.check 8 71 sn475=true := by
  have ks : children sn475=[sn476,sn477] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n476,n477]

def sn460 : State := ⟨2,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n460 : Phys.check 8 72 sn460=true := by
  have ks : children sn460=[sn461,sn475] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n461,n475]

def sn479 : State := ⟨3,7,11,2,[⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n479 : Phys.check 8 71 sn479=true := by
  decide +kernel

def sn480 : State := ⟨5,7,11,2,[⟨4,2,(-17)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],5⟩
theorem n480 : Phys.check 8 71 sn480=true := by
  decide +kernel

def sn478 : State := ⟨4,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n478 : Phys.check 8 72 sn478=true := by
  have ks : children sn478=[sn479,sn480] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n479,n480]

def sn459 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n459 : Phys.check 8 73 sn459=true := by
  have ks : children sn459=[sn460,sn478] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n460,n478]

def sn450 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n450 : Phys.check 8 74 sn450=true := by
  have ks : children sn450=[sn451,sn458,sn459] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n451,n458,n459]

def sn364 : State := ⟨1,3,1,2,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n364 : Phys.check 8 75 sn364=true := by
  have ks : children sn364=[sn365,sn394,sn449,sn450] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n365,n394,n449,n450]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_03 :
    RecamanExcursionBand.Phys.check 8 75 (⟨1,3,1,2,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩ : RecamanExcursionBand.State) = true := by
  exact RecamanExcursionBand.Cert8.n364
