import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_02

Topic: combinatorics   Node: 418efe835f53

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, floor excursion, floor excursion, ordinary rise, credited rise / floor excursion, floor excursion, ordinary rise, descent, floor excursion.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn163 : State := ⟨0,4,4,5,[⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n163 : Phys.check 8 71 sn163=true := by
  decide +kernel

def sn165 : State := ⟨0,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n165 : Phys.check 8 70 sn165=true := by
  decide +kernel

def sn166 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n166 : Phys.check 8 70 sn166=true := by
  decide +kernel

def sn167 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩,⟨0,2,3,1⟩],5⟩
theorem n167 : Phys.check 8 70 sn167=true := by
  decide +kernel

def sn168 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n168 : Phys.check 8 70 sn168=true := by
  decide +kernel

def sn171 : State := ⟨0,8,8,4,[⟨1,4,0⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,2,3,1⟩],6⟩
theorem n171 : Phys.check 8 68 sn171=true := by
  decide +kernel

def sn172 : State := ⟨2,8,8,4,[⟨1,4,0⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,2,3,1⟩],6⟩
theorem n172 : Phys.check 8 68 sn172=true := by
  decide +kernel

def sn173 : State := ⟨2,8,8,4,[⟨1,4,0⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,4⟩,⟨0,2,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n173 : Phys.check 8 68 sn173=true := by
  decide +kernel

def sn174 : State := ⟨2,8,8,4,[⟨1,4,0⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,8⟩,⟨0,2,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n174 : Phys.check 8 68 sn174=true := by
  decide +kernel

def sn175 : State := ⟨2,8,8,4,[⟨1,4,0⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,8⟩,⟨0,2,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n175 : Phys.check 8 68 sn175=true := by
  decide +kernel

def sn170 : State := ⟨1,7,7,4,[⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n170 : Phys.check 8 69 sn170=true := by
  have ks : children sn170=[sn171,sn172,sn173,sn174,sn175] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n171,n172,n173,n174,n175]

def sn176 : State := ⟨3,7,7,4,[⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,2,3,1⟩],6⟩
theorem n176 : Phys.check 8 69 sn176=true := by
  decide +kernel

def sn169 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n169 : Phys.check 8 70 sn169=true := by
  have ks : children sn169=[sn170,sn176] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n170,n176]

def sn177 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n177 : Phys.check 8 70 sn177=true := by
  decide +kernel

def sn178 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,5⟩,⟨0,2,3,1⟩],5⟩
theorem n178 : Phys.check 8 70 sn178=true := by
  decide +kernel

def sn164 : State := ⟨1,5,4,4,[⟨0,4,4⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n164 : Phys.check 8 71 sn164=true := by
  have ks : children sn164=[sn165,sn166,sn167,sn168,sn169,sn177,sn178] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n165,n166,n167,n168,n169,n177,n178]

def sn162 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n162 : Phys.check 8 72 sn162=true := by
  have ks : children sn162=[sn163,sn164] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n163,n164]

def sn181 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n181 : Phys.check 8 70 sn181=true := by
  decide +kernel

def sn182 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n182 : Phys.check 8 70 sn182=true := by
  decide +kernel

def sn180 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n180 : Phys.check 8 71 sn180=true := by
  have ks : children sn180=[sn181,sn182] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n181,n182]

def sn184 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n184 : Phys.check 8 70 sn184=true := by
  decide +kernel

def sn185 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n185 : Phys.check 8 70 sn185=true := by
  decide +kernel

def sn189 : State := ⟨0,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n189 : Phys.check 8 67 sn189=true := by
  decide +kernel

def sn190 : State := ⟨2,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n190 : Phys.check 8 67 sn190=true := by
  decide +kernel

def sn191 : State := ⟨2,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,13⟩,⟨0,2,3,1⟩],5⟩
theorem n191 : Phys.check 8 67 sn191=true := by
  decide +kernel

def sn192 : State := ⟨2,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,13⟩,⟨0,2,3,1⟩],5⟩
theorem n192 : Phys.check 8 67 sn192=true := by
  decide +kernel

def sn188 : State := ⟨1,9,12,3,[⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n188 : Phys.check 8 68 sn188=true := by
  have ks : children sn188=[sn189,sn190,sn191,sn192] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n189,n190,n191,n192]

def sn193 : State := ⟨3,9,12,3,[⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n193 : Phys.check 8 68 sn193=true := by
  decide +kernel

def sn187 : State := ⟨2,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n187 : Phys.check 8 69 sn187=true := by
  have ks : children sn187=[sn188,sn193] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n188,n193]

def sn194 : State := ⟨4,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n194 : Phys.check 8 69 sn194=true := by
  decide +kernel

def sn186 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n186 : Phys.check 8 70 sn186=true := by
  have ks : children sn186=[sn187,sn194] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n187,n194]

def sn183 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n183 : Phys.check 8 71 sn183=true := by
  have ks : children sn183=[sn184,sn185,sn186] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n184,n185,n186]

def sn197 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n197 : Phys.check 8 69 sn197=true := by
  decide +kernel

def sn198 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n198 : Phys.check 8 69 sn198=true := by
  decide +kernel

def sn199 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n199 : Phys.check 8 69 sn199=true := by
  decide +kernel

def sn196 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n196 : Phys.check 8 70 sn196=true := by
  have ks : children sn196=[sn197,sn198,sn199] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n197,n198,n199]

def sn200 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n200 : Phys.check 8 70 sn200=true := by
  decide +kernel

def sn206 : State := ⟨0,10,13,5,[⟨0,4,13⟩,⟨0,3,13⟩,⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],7⟩
theorem n206 : Phys.check 8 65 sn206=true := by
  decide +kernel

def sn207 : State := ⟨1,11,13,4,[⟨0,4,13⟩,⟨0,3,13⟩,⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n207 : Phys.check 8 65 sn207=true := by
  decide +kernel

def sn205 : State := ⟨0,10,13,4,[⟨0,3,13⟩,⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n205 : Phys.check 8 66 sn205=true := by
  have ks : children sn205=[sn206,sn207] := rfl
  apply Phys.branchCertificate (f:=65) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n206,n207]

def sn208 : State := ⟨1,11,13,3,[⟨0,3,13⟩,⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n208 : Phys.check 8 66 sn208=true := by
  decide +kernel

def sn204 : State := ⟨0,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n204 : Phys.check 8 67 sn204=true := by
  have ks : children sn204=[sn205,sn208] := rfl
  apply Phys.branchCertificate (f:=66) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n205,n208]

def sn209 : State := ⟨2,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n209 : Phys.check 8 67 sn209=true := by
  decide +kernel

def sn210 : State := ⟨2,10,13,3,[⟨1,3,3⟩,⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,13⟩,⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n210 : Phys.check 8 67 sn210=true := by
  decide +kernel

def sn203 : State := ⟨1,9,12,3,[⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n203 : Phys.check 8 68 sn203=true := by
  have ks : children sn203=[sn204,sn209,sn210] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n204,n209,n210]

def sn211 : State := ⟨3,9,12,3,[⟨2,3,(-6)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n211 : Phys.check 8 68 sn211=true := by
  decide +kernel

def sn202 : State := ⟨2,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n202 : Phys.check 8 69 sn202=true := by
  have ks : children sn202=[sn203,sn211] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n203,n211]

def sn214 : State := ⟨2,10,17,3,[⟨3,3,(-13)⟩,⟨4,3,(-22)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n214 : Phys.check 8 67 sn214=true := by
  decide +kernel

def sn215 : State := ⟨4,10,17,3,[⟨3,3,(-13)⟩,⟨4,3,(-22)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n215 : Phys.check 8 67 sn215=true := by
  decide +kernel

def sn216 : State := ⟨4,10,17,3,[⟨3,3,(-13)⟩,⟨4,3,(-22)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n216 : Phys.check 8 67 sn216=true := by
  decide +kernel

def sn213 : State := ⟨3,9,14,3,[⟨4,3,(-22)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n213 : Phys.check 8 68 sn213=true := by
  have ks : children sn213=[sn214,sn215,sn216] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n214,n215,n216]

def sn217 : State := ⟨5,9,14,3,[⟨4,3,(-22)⟩,⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n217 : Phys.check 8 68 sn217=true := by
  decide +kernel

def sn212 : State := ⟨4,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n212 : Phys.check 8 69 sn212=true := by
  have ks : children sn212=[sn213,sn217] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n213,n217]

def sn201 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n201 : Phys.check 8 70 sn201=true := by
  have ks : children sn201=[sn202,sn212] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n202,n212]

def sn195 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n195 : Phys.check 8 71 sn195=true := by
  have ks : children sn195=[sn196,sn200,sn201] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n196,n200,n201]

def sn218 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n218 : Phys.check 8 71 sn218=true := by
  decide +kernel

def sn179 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n179 : Phys.check 8 72 sn179=true := by
  have ks : children sn179=[sn180,sn183,sn195,sn218] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n180,n183,n195,n218]

def sn161 : State := ⟨0,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n161 : Phys.check 8 73 sn161=true := by
  have ks : children sn161=[sn162,sn179] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n162,n179]

def sn222 : State := ⟨0,6,7,4,[⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n222 : Phys.check 8 70 sn222=true := by
  decide +kernel

def sn224 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n224 : Phys.check 8 69 sn224=true := by
  decide +kernel

def sn225 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n225 : Phys.check 8 69 sn225=true := by
  decide +kernel

def sn226 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n226 : Phys.check 8 69 sn226=true := by
  decide +kernel

def sn227 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n227 : Phys.check 8 69 sn227=true := by
  decide +kernel

def sn223 : State := ⟨1,7,7,3,[⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n223 : Phys.check 8 70 sn223=true := by
  have ks : children sn223=[sn224,sn225,sn226,sn227] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n224,n225,n226,n227]

def sn221 : State := ⟨0,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n221 : Phys.check 8 71 sn221=true := by
  have ks : children sn221=[sn222,sn223] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n222,n223]

def sn229 : State := ⟨1,7,9,3,[⟨2,3,(-5)⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n229 : Phys.check 8 70 sn229=true := by
  decide +kernel

def sn230 : State := ⟨3,7,9,3,[⟨2,3,(-5)⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n230 : Phys.check 8 70 sn230=true := by
  decide +kernel

def sn228 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n228 : Phys.check 8 71 sn228=true := by
  have ks : children sn228=[sn229,sn230] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n229,n230]

def sn231 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,7⟩,⟨0,2,3,1⟩],4⟩
theorem n231 : Phys.check 8 71 sn231=true := by
  decide +kernel

def sn232 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,7⟩,⟨0,2,3,1⟩],4⟩
theorem n232 : Phys.check 8 71 sn232=true := by
  decide +kernel

def sn220 : State := ⟨1,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n220 : Phys.check 8 72 sn220=true := by
  have ks : children sn220=[sn221,sn228,sn231,sn232] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n221,n228,n231,n232]

def sn234 : State := ⟨2,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n234 : Phys.check 8 71 sn234=true := by
  decide +kernel

def sn235 : State := ⟨4,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n235 : Phys.check 8 71 sn235=true := by
  decide +kernel

def sn240 : State := ⟨0,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n240 : Phys.check 8 67 sn240=true := by
  decide +kernel

def sn241 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n241 : Phys.check 8 67 sn241=true := by
  decide +kernel

def sn242 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,19⟩,⟨0,2,3,1⟩],5⟩
theorem n242 : Phys.check 8 67 sn242=true := by
  decide +kernel

def sn243 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,19⟩,⟨0,2,3,1⟩],5⟩
theorem n243 : Phys.check 8 67 sn243=true := by
  decide +kernel

def sn239 : State := ⟨1,9,18,3,[⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n239 : Phys.check 8 68 sn239=true := by
  have ks : children sn239=[sn240,sn241,sn242,sn243] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n240,n241,n242,n243]

def sn244 : State := ⟨3,9,18,3,[⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n244 : Phys.check 8 68 sn244=true := by
  decide +kernel

def sn238 : State := ⟨2,8,16,3,[⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n238 : Phys.check 8 69 sn238=true := by
  have ks : children sn238=[sn239,sn244] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n239,n244]

def sn245 : State := ⟨4,8,16,3,[⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n245 : Phys.check 8 69 sn245=true := by
  decide +kernel

def sn237 : State := ⟨3,7,13,3,[⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n237 : Phys.check 8 70 sn237=true := by
  have ks : children sn237=[sn238,sn245] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n238,n245]

def sn246 : State := ⟨5,7,13,3,[⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n246 : Phys.check 8 70 sn246=true := by
  decide +kernel

def sn236 : State := ⟨4,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n236 : Phys.check 8 71 sn236=true := by
  have ks : children sn236=[sn237,sn246] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n237,n246]

def sn233 : State := ⟨3,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n233 : Phys.check 8 72 sn233=true := by
  have ks : children sn233=[sn234,sn235,sn236] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n234,n235,n236]

def sn219 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n219 : Phys.check 8 73 sn219=true := by
  have ks : children sn219=[sn220,sn233] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n220,n233]

def sn247 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,4⟩,⟨0,2,3,1⟩],3⟩
theorem n247 : Phys.check 8 73 sn247=true := by
  decide +kernel

def sn248 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,4⟩,⟨0,2,3,1⟩],3⟩
theorem n248 : Phys.check 8 73 sn248=true := by
  decide +kernel

def sn160 : State := ⟨1,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],3⟩
theorem n160 : Phys.check 8 74 sn160=true := by
  have ks : children sn160=[sn161,sn219,sn247,sn248] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n161,n219,n247,n248]

def sn253 : State := ⟨0,6,9,4,[⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n253 : Phys.check 8 70 sn253=true := by
  decide +kernel

def sn255 : State := ⟨0,8,10,3,[⟨1,3,2⟩,⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n255 : Phys.check 8 69 sn255=true := by
  decide +kernel

def sn256 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n256 : Phys.check 8 69 sn256=true := by
  decide +kernel

def sn257 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,10⟩,⟨0,2,3,1⟩],5⟩
theorem n257 : Phys.check 8 69 sn257=true := by
  decide +kernel

def sn258 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,10⟩,⟨0,2,3,1⟩],5⟩
theorem n258 : Phys.check 8 69 sn258=true := by
  decide +kernel

def sn254 : State := ⟨1,7,9,3,[⟨0,3,9⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n254 : Phys.check 8 70 sn254=true := by
  have ks : children sn254=[sn255,sn256,sn257,sn258] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n255,n256,n257,n258]

def sn252 : State := ⟨0,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n252 : Phys.check 8 71 sn252=true := by
  have ks : children sn252=[sn253,sn254] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n253,n254]

def sn260 : State := ⟨1,7,11,3,[⟨2,3,(-3)⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n260 : Phys.check 8 70 sn260=true := by
  decide +kernel

def sn261 : State := ⟨3,7,11,3,[⟨2,3,(-3)⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n261 : Phys.check 8 70 sn261=true := by
  decide +kernel

def sn259 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n259 : Phys.check 8 71 sn259=true := by
  have ks : children sn259=[sn260,sn261] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n260,n261]

def sn262 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,9⟩,⟨0,2,3,1⟩],4⟩
theorem n262 : Phys.check 8 71 sn262=true := by
  decide +kernel

def sn264 : State := ⟨1,7,11,3,[⟨2,3,(-3)⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩,⟨0,2,3,1⟩],4⟩
theorem n264 : Phys.check 8 70 sn264=true := by
  decide +kernel

def sn265 : State := ⟨3,7,11,3,[⟨2,3,(-3)⟩,⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩,⟨0,2,3,1⟩],5⟩
theorem n265 : Phys.check 8 70 sn265=true := by
  decide +kernel

def sn263 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩,⟨0,2,3,1⟩],4⟩
theorem n263 : Phys.check 8 71 sn263=true := by
  have ks : children sn263=[sn264,sn265] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n264,n265]

def sn251 : State := ⟨1,5,8,3,[⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n251 : Phys.check 8 72 sn251=true := by
  have ks : children sn251=[sn252,sn259,sn262,sn263] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n252,n259,n262,n263]

def sn267 : State := ⟨2,6,11,3,[⟨3,3,(-7)⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n267 : Phys.check 8 71 sn267=true := by
  decide +kernel

def sn268 : State := ⟨4,6,11,3,[⟨3,3,(-7)⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n268 : Phys.check 8 71 sn268=true := by
  decide +kernel

def sn266 : State := ⟨3,5,8,3,[⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n266 : Phys.check 8 72 sn266=true := by
  have ks : children sn266=[sn267,sn268] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n267,n268]

def sn250 : State := ⟨2,4,6,3,[⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n250 : Phys.check 8 73 sn250=true := by
  have ks : children sn250=[sn251,sn266] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n251,n266]

def sn272 : State := ⟨1,7,15,3,[⟨2,3,1⟩,⟨3,3,(-5)⟩,⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n272 : Phys.check 8 70 sn272=true := by
  decide +kernel

def sn273 : State := ⟨3,7,15,3,[⟨2,3,1⟩,⟨3,3,(-5)⟩,⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n273 : Phys.check 8 70 sn273=true := by
  decide +kernel

def sn271 : State := ⟨2,6,13,3,[⟨3,3,(-5)⟩,⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n271 : Phys.check 8 71 sn271=true := by
  have ks : children sn271=[sn272,sn273] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n272,n273]

def sn274 : State := ⟨4,6,13,3,[⟨3,3,(-5)⟩,⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n274 : Phys.check 8 71 sn274=true := by
  decide +kernel

def sn270 : State := ⟨3,5,10,3,[⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n270 : Phys.check 8 72 sn270=true := by
  have ks : children sn270=[sn271,sn274] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n271,n274]

def sn275 : State := ⟨5,5,10,3,[⟨4,3,(-10)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n275 : Phys.check 8 72 sn275=true := by
  decide +kernel

def sn269 : State := ⟨4,4,6,3,[⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n269 : Phys.check 8 73 sn269=true := by
  have ks : children sn269=[sn270,sn275] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n270,n275]

def sn249 : State := ⟨3,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n249 : Phys.check 8 74 sn249=true := by
  have ks : children sn249=[sn250,sn269] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n250,n269]

def sn159 : State := ⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],3⟩
theorem n159 : Phys.check 8 75 sn159=true := by
  have ks : children sn159=[sn160,sn249] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n160,n249]

def sn280 : State := ⟨0,2,1,5,[⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n280 : Phys.check 8 73 sn280=true := by
  decide +kernel

def sn282 : State := ⟨0,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n282 : Phys.check 8 72 sn282=true := by
  decide +kernel

def sn283 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n283 : Phys.check 8 72 sn283=true := by
  decide +kernel

def sn286 : State := ⟨0,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n286 : Phys.check 8 70 sn286=true := by
  decide +kernel

def sn287 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n287 : Phys.check 8 70 sn287=true := by
  decide +kernel

def sn288 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,4⟩,⟨0,3,4,1⟩],5⟩
theorem n288 : Phys.check 8 70 sn288=true := by
  decide +kernel

def sn289 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n289 : Phys.check 8 70 sn289=true := by
  decide +kernel

def sn290 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n290 : Phys.check 8 70 sn290=true := by
  decide +kernel

def sn291 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n291 : Phys.check 8 70 sn291=true := by
  decide +kernel

def sn285 : State := ⟨1,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n285 : Phys.check 8 71 sn285=true := by
  have ks : children sn285=[sn286,sn287,sn288,sn289,sn290,sn291] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n286,n287,n288,n289,n290,n291]

def sn292 : State := ⟨3,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n292 : Phys.check 8 71 sn292=true := by
  decide +kernel

def sn284 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n284 : Phys.check 8 72 sn284=true := by
  have ks : children sn284=[sn285,sn292] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n285,n292]

def sn293 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],5⟩
theorem n293 : Phys.check 8 72 sn293=true := by
  decide +kernel

def sn281 : State := ⟨1,3,1,4,[⟨0,4,1⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n281 : Phys.check 8 73 sn281=true := by
  have ks : children sn281=[sn282,sn283,sn284,sn293] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n282,n283,n284,n293]

def sn279 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n279 : Phys.check 8 74 sn279=true := by
  have ks : children sn279=[sn280,sn281] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n280,n281]

def sn296 : State := ⟨0,4,2,4,[⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n296 : Phys.check 8 72 sn296=true := by
  decide +kernel

def sn298 : State := ⟨0,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n298 : Phys.check 8 71 sn298=true := by
  decide +kernel

def sn299 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n299 : Phys.check 8 71 sn299=true := by
  decide +kernel

def sn300 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩],5⟩
theorem n300 : Phys.check 8 71 sn300=true := by
  decide +kernel

def sn301 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,3⟩],5⟩
theorem n301 : Phys.check 8 71 sn301=true := by
  decide +kernel

def sn302 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,3⟩],5⟩
theorem n302 : Phys.check 8 71 sn302=true := by
  decide +kernel

def sn303 : State := ⟨2,6,3,3,[⟨1,3,(-3)⟩,⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,3⟩],5⟩
theorem n303 : Phys.check 8 71 sn303=true := by
  decide +kernel

def sn297 : State := ⟨1,5,2,3,[⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n297 : Phys.check 8 72 sn297=true := by
  have ks : children sn297=[sn298,sn299,sn300,sn301,sn302,sn303] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n298,n299,n300,n301,n302,n303]

def sn295 : State := ⟨0,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n295 : Phys.check 8 73 sn295=true := by
  have ks : children sn295=[sn296,sn297] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n296,n297]

def sn306 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n306 : Phys.check 8 71 sn306=true := by
  decide +kernel

def sn307 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n307 : Phys.check 8 71 sn307=true := by
  decide +kernel

def sn309 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n309 : Phys.check 8 70 sn309=true := by
  decide +kernel

def sn310 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n310 : Phys.check 8 70 sn310=true := by
  decide +kernel

def sn308 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n308 : Phys.check 8 71 sn308=true := by
  have ks : children sn308=[sn309,sn310] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n309,n310]

def sn311 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,5⟩],5⟩
theorem n311 : Phys.check 8 71 sn311=true := by
  decide +kernel

def sn312 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩],5⟩
theorem n312 : Phys.check 8 71 sn312=true := by
  decide +kernel

def sn313 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩],5⟩
theorem n313 : Phys.check 8 71 sn313=true := by
  decide +kernel

def sn305 : State := ⟨1,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n305 : Phys.check 8 72 sn305=true := by
  have ks : children sn305=[sn306,sn307,sn308,sn311,sn312,sn313] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n306,n307,n308,n311,n312,n313]

def sn314 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n314 : Phys.check 8 72 sn314=true := by
  decide +kernel

def sn304 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n304 : Phys.check 8 73 sn304=true := by
  have ks : children sn304=[sn305,sn314] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n305,n314]

def sn318 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n318 : Phys.check 8 70 sn318=true := by
  decide +kernel

def sn320 : State := ⟨0,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n320 : Phys.check 8 69 sn320=true := by
  decide +kernel

def sn321 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n321 : Phys.check 8 69 sn321=true := by
  decide +kernel

def sn322 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,6⟩,⟨0,2,3,1⟩],5⟩
theorem n322 : Phys.check 8 69 sn322=true := by
  decide +kernel

def sn323 : State := ⟨2,8,6,3,[⟨1,3,(-2)⟩,⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,6⟩,⟨0,2,3,1⟩],5⟩
theorem n323 : Phys.check 8 69 sn323=true := by
  decide +kernel

def sn319 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n319 : Phys.check 8 70 sn319=true := by
  have ks : children sn319=[sn320,sn321,sn322,sn323] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n320,n321,n322,n323]

def sn317 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n317 : Phys.check 8 71 sn317=true := by
  have ks : children sn317=[sn318,sn319] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n318,n319]

def sn326 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n326 : Phys.check 8 69 sn326=true := by
  decide +kernel

def sn327 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n327 : Phys.check 8 69 sn327=true := by
  decide +kernel

def sn328 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n328 : Phys.check 8 69 sn328=true := by
  decide +kernel

def sn329 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,2,3,1⟩],5⟩
theorem n329 : Phys.check 8 69 sn329=true := by
  decide +kernel

def sn325 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n325 : Phys.check 8 70 sn325=true := by
  have ks : children sn325=[sn326,sn327,sn328,sn329] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n326,n327,n328,n329]

def sn330 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n330 : Phys.check 8 70 sn330=true := by
  decide +kernel

def sn324 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n324 : Phys.check 8 71 sn324=true := by
  have ks : children sn324=[sn325,sn330] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n325,n330]

def sn334 : State := ⟨0,8,8,4,[⟨0,3,8⟩,⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n334 : Phys.check 8 68 sn334=true := by
  decide +kernel

def sn335 : State := ⟨1,9,8,3,[⟨0,3,8⟩,⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n335 : Phys.check 8 68 sn335=true := by
  decide +kernel

def sn333 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n333 : Phys.check 8 69 sn333=true := by
  have ks : children sn333=[sn334,sn335] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n334,n335]

def sn336 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n336 : Phys.check 8 69 sn336=true := by
  decide +kernel

def sn337 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n337 : Phys.check 8 69 sn337=true := by
  decide +kernel

def sn332 : State := ⟨1,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n332 : Phys.check 8 70 sn332=true := by
  have ks : children sn332=[sn333,sn336,sn337] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n333,n336,n337]

def sn339 : State := ⟨2,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n339 : Phys.check 8 69 sn339=true := by
  decide +kernel

def sn340 : State := ⟨4,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],6⟩
theorem n340 : Phys.check 8 69 sn340=true := by
  decide +kernel

def sn341 : State := ⟨4,8,10,3,[⟨3,3,(-14)⟩,⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n341 : Phys.check 8 69 sn341=true := by
  decide +kernel

def sn338 : State := ⟨3,7,7,3,[⟨2,3,(-7)⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],5⟩
theorem n338 : Phys.check 8 70 sn338=true := by
  have ks : children sn338=[sn339,sn340,sn341] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n339,n340,n341]

def sn331 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n331 : Phys.check 8 71 sn331=true := by
  have ks : children sn331=[sn332,sn338] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n332,n338]

def sn342 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,2,3,1⟩],4⟩
theorem n342 : Phys.check 8 71 sn342=true := by
  decide +kernel

def sn316 : State := ⟨1,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n316 : Phys.check 8 72 sn316=true := by
  have ks : children sn316=[sn317,sn324,sn331,sn342] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n317,n324,n331,n342]

def sn345 : State := ⟨1,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n345 : Phys.check 8 70 sn345=true := by
  decide +kernel

def sn346 : State := ⟨3,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n346 : Phys.check 8 70 sn346=true := by
  decide +kernel

def sn349 : State := ⟨1,9,14,3,[⟨2,3,(-4)⟩,⟨3,3,(-12)⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,2,3,1⟩],5⟩
theorem n349 : Phys.check 8 68 sn349=true := by
  decide +kernel

def sn350 : State := ⟨3,9,14,3,[⟨2,3,(-4)⟩,⟨3,3,(-12)⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,2,3,1⟩],6⟩
theorem n350 : Phys.check 8 68 sn350=true := by
  decide +kernel

def sn348 : State := ⟨2,8,12,3,[⟨3,3,(-12)⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,2,3,1⟩],5⟩
theorem n348 : Phys.check 8 69 sn348=true := by
  have ks : children sn348=[sn349,sn350] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n349,n350]

def sn351 : State := ⟨4,8,12,3,[⟨3,3,(-12)⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,2,3,1⟩],6⟩
theorem n351 : Phys.check 8 69 sn351=true := by
  decide +kernel

def sn347 : State := ⟨3,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,2,3,3⟩,⟨0,2,3,1⟩],5⟩
theorem n347 : Phys.check 8 70 sn347=true := by
  have ks : children sn347=[sn348,sn351] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n348,n351]

def sn344 : State := ⟨2,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n344 : Phys.check 8 71 sn344=true := by
  have ks : children sn344=[sn345,sn346,sn347] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n345,n346,n347]

def sn352 : State := ⟨4,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],6⟩
theorem n352 : Phys.check 8 71 sn352=true := by
  decide +kernel

def sn343 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n343 : Phys.check 8 72 sn343=true := by
  have ks : children sn343=[sn344,sn352] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n344,n352]

def sn315 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n315 : Phys.check 8 73 sn315=true := by
  have ks : children sn315=[sn316,sn343] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n316,n343]

def sn353 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩],4⟩
theorem n353 : Phys.check 8 73 sn353=true := by
  decide +kernel

def sn357 : State := ⟨0,6,5,4,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],6⟩
theorem n357 : Phys.check 8 70 sn357=true := by
  decide +kernel

def sn358 : State := ⟨1,7,5,3,[⟨0,3,5⟩,⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n358 : Phys.check 8 70 sn358=true := by
  decide +kernel

def sn356 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n356 : Phys.check 8 71 sn356=true := by
  have ks : children sn356=[sn357,sn358] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n357,n358]

def sn359 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n359 : Phys.check 8 71 sn359=true := by
  decide +kernel

def sn360 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,1,3,2⟩],4⟩
theorem n360 : Phys.check 8 71 sn360=true := by
  decide +kernel

def sn355 : State := ⟨1,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n355 : Phys.check 8 72 sn355=true := by
  have ks : children sn355=[sn356,sn359,sn360] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n356,n359,n360]

def sn362 : State := ⟨2,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n362 : Phys.check 8 71 sn362=true := by
  decide +kernel

def sn363 : State := ⟨4,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],6⟩
theorem n363 : Phys.check 8 71 sn363=true := by
  decide +kernel

def sn361 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n361 : Phys.check 8 72 sn361=true := by
  have ks : children sn361=[sn362,sn363] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n362,n363]

def sn354 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n354 : Phys.check 8 73 sn354=true := by
  have ks : children sn354=[sn355,sn361] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n355,n361]

def sn294 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n294 : Phys.check 8 74 sn294=true := by
  have ks : children sn294=[sn295,sn304,sn315,sn353,sn354] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n295,n304,n315,n353,n354]

def sn278 : State := ⟨0,2,1,3,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n278 : Phys.check 8 75 sn278=true := by
  have ks : children sn278=[sn279,sn294] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n279,n294]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_02 :
    RecamanExcursionBand.Phys.check 8 75 (⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],3⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 75 (⟨0,2,1,3,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n159,RecamanExcursionBand.Cert8.n278⟩
