import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_seven_height_band_certificate_group_02

Topic: combinatorics   Node: b6a96ddeb680

Provenance: helper lemma. OP-2872. Part of the width-seven certificate checked by the physical height-band transfer theorem.

The seven-height physical search accepts each displayed state with the stated remaining fuel. These states partition branches of the finite root check.
-/

namespace RecamanExcursionBand.Cert7
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn150 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n150 : Phys.check 7 49 sn150=true := by
  decide +kernel

def sn152 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n152 : Phys.check 7 48 sn152=true := by
  decide +kernel

def sn153 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n153 : Phys.check 7 48 sn153=true := by
  decide +kernel

def sn154 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n154 : Phys.check 7 48 sn154=true := by
  decide +kernel

def sn155 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩],4⟩
theorem n155 : Phys.check 7 48 sn155=true := by
  decide +kernel

def sn156 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩],4⟩
theorem n156 : Phys.check 7 48 sn156=true := by
  decide +kernel

def sn151 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n151 : Phys.check 7 49 sn151=true := by
  have ks : children sn151=[sn152,sn153,sn154,sn155,sn156] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n152,n153,n154,n155,n156]

def sn149 : State := ⟨0,4,4,2,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n149 : Phys.check 7 50 sn149=true := by
  have ks : children sn149=[sn150,sn151] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n150,n151]

def sn158 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n158 : Phys.check 7 49 sn158=true := by
  decide +kernel

def sn159 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n159 : Phys.check 7 49 sn159=true := by
  decide +kernel

def sn160 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,5⟩],3⟩
theorem n160 : Phys.check 7 49 sn160=true := by
  decide +kernel

def sn157 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n157 : Phys.check 7 50 sn157=true := by
  have ks : children sn157=[sn158,sn159,sn160] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n158,n159,n160]

def sn148 : State := ⟨0,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n148 : Phys.check 7 51 sn148=true := by
  have ks : children sn148=[sn149,sn157] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n149,n157]

def sn163 : State := ⟨0,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n163 : Phys.check 7 49 sn163=true := by
  decide +kernel

def sn164 : State := ⟨2,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n164 : Phys.check 7 49 sn164=true := by
  decide +kernel

def sn165 : State := ⟨2,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,7⟩],3⟩
theorem n165 : Phys.check 7 49 sn165=true := by
  decide +kernel

def sn162 : State := ⟨1,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n162 : Phys.check 7 50 sn162=true := by
  have ks : children sn162=[sn163,sn164,sn165] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n163,n164,n165]

def sn167 : State := ⟨2,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n167 : Phys.check 7 49 sn167=true := by
  decide +kernel

def sn168 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n168 : Phys.check 7 49 sn168=true := by
  decide +kernel

def sn169 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n169 : Phys.check 7 49 sn169=true := by
  decide +kernel

def sn166 : State := ⟨3,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n166 : Phys.check 7 50 sn166=true := by
  have ks : children sn166=[sn167,sn168,sn169] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n167,n168,n169]

def sn161 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n161 : Phys.check 7 51 sn161=true := by
  have ks : children sn161=[sn162,sn166] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n162,n166]

def sn174 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],5⟩
theorem n174 : Phys.check 7 47 sn174=true := by
  decide +kernel

def sn176 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],5⟩
theorem n176 : Phys.check 7 46 sn176=true := by
  decide +kernel

def sn177 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],5⟩
theorem n177 : Phys.check 7 46 sn177=true := by
  decide +kernel

def sn178 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,4⟩],4⟩
theorem n178 : Phys.check 7 46 sn178=true := by
  decide +kernel

def sn179 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,8⟩,⟨0,0,1,4⟩],4⟩
theorem n179 : Phys.check 7 46 sn179=true := by
  decide +kernel

def sn180 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,4⟩],4⟩
theorem n180 : Phys.check 7 46 sn180=true := by
  decide +kernel

def sn175 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],4⟩
theorem n175 : Phys.check 7 47 sn175=true := by
  have ks : children sn175=[sn176,sn177,sn178,sn179,sn180] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n176,n177,n178,n179,n180]

def sn173 : State := ⟨0,6,7,2,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],4⟩
theorem n173 : Phys.check 7 48 sn173=true := by
  have ks : children sn173=[sn174,sn175] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n174,n175]

def sn181 : State := ⟨1,7,7,1,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n181 : Phys.check 7 48 sn181=true := by
  decide +kernel

def sn172 : State := ⟨0,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n172 : Phys.check 7 49 sn172=true := by
  have ks : children sn172=[sn173,sn181] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n173,n181]

def sn182 : State := ⟨2,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n182 : Phys.check 7 49 sn182=true := by
  decide +kernel

def sn171 : State := ⟨1,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],2⟩
theorem n171 : Phys.check 7 50 sn171=true := by
  have ks : children sn171=[sn172,sn182] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n172,n182]

def sn184 : State := ⟨2,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n184 : Phys.check 7 49 sn184=true := by
  decide +kernel

def sn185 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],4⟩
theorem n185 : Phys.check 7 49 sn185=true := by
  decide +kernel

def sn187 : State := ⟨3,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n187 : Phys.check 7 48 sn187=true := by
  decide +kernel

def sn188 : State := ⟨5,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],4⟩
theorem n188 : Phys.check 7 48 sn188=true := by
  decide +kernel

def sn186 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n186 : Phys.check 7 49 sn186=true := by
  have ks : children sn186=[sn187,sn188] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n187,n188]

def sn183 : State := ⟨3,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],3⟩
theorem n183 : Phys.check 7 50 sn183=true := by
  have ks : children sn183=[sn184,sn185,sn186] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n184,n185,n186]

def sn170 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],2⟩
theorem n170 : Phys.check 7 51 sn170=true := by
  have ks : children sn170=[sn171,sn183] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n171,n183]

def sn147 : State := ⟨1,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n147 : Phys.check 7 52 sn147=true := by
  have ks : children sn147=[sn148,sn161,sn170] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n148,n161,n170]

def sn192 : State := ⟨0,6,9,1,[⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n192 : Phys.check 7 49 sn192=true := by
  decide +kernel

def sn193 : State := ⟨2,6,9,1,[⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n193 : Phys.check 7 49 sn193=true := by
  decide +kernel

def sn194 : State := ⟨2,6,9,1,[⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,9⟩],3⟩
theorem n194 : Phys.check 7 49 sn194=true := by
  decide +kernel

def sn191 : State := ⟨1,5,8,1,[⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n191 : Phys.check 7 50 sn191=true := by
  have ks : children sn191=[sn192,sn193,sn194] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n192,n193,n194]

def sn195 : State := ⟨3,5,8,1,[⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n195 : Phys.check 7 50 sn195=true := by
  decide +kernel

def sn190 : State := ⟨2,4,6,1,[⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n190 : Phys.check 7 51 sn190=true := by
  have ks : children sn190=[sn191,sn195] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n191,n195]

def sn196 : State := ⟨4,4,6,1,[⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n196 : Phys.check 7 51 sn196=true := by
  decide +kernel

def sn189 : State := ⟨3,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n189 : Phys.check 7 52 sn189=true := by
  have ks : children sn189=[sn190,sn196] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n190,n196]

def sn146 : State := ⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n146 : Phys.check 7 53 sn146=true := by
  have ks : children sn146=[sn147,sn189] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n147,n189]

def sn202 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n202 : Phys.check 7 48 sn202=true := by
  decide +kernel

def sn204 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n204 : Phys.check 7 47 sn204=true := by
  decide +kernel

def sn205 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n205 : Phys.check 7 47 sn205=true := by
  decide +kernel

def sn206 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,0,1,1⟩],4⟩
theorem n206 : Phys.check 7 47 sn206=true := by
  decide +kernel

def sn207 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,0,1,1⟩],4⟩
theorem n207 : Phys.check 7 47 sn207=true := by
  decide +kernel

def sn208 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,0,1,1⟩],4⟩
theorem n208 : Phys.check 7 47 sn208=true := by
  decide +kernel

def sn203 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n203 : Phys.check 7 48 sn203=true := by
  have ks : children sn203=[sn204,sn205,sn206,sn207,sn208] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n204,n205,n206,n207,n208]

def sn201 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n201 : Phys.check 7 49 sn201=true := by
  have ks : children sn201=[sn202,sn203] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n202,n203]

def sn211 : State := ⟨0,6,5,3,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n211 : Phys.check 7 47 sn211=true := by
  decide +kernel

def sn212 : State := ⟨1,7,5,2,[⟨0,2,5⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n212 : Phys.check 7 47 sn212=true := by
  decide +kernel

def sn210 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n210 : Phys.check 7 48 sn210=true := by
  have ks : children sn210=[sn211,sn212] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n211,n212]

def sn215 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n215 : Phys.check 7 46 sn215=true := by
  decide +kernel

def sn216 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n216 : Phys.check 7 46 sn216=true := by
  decide +kernel

def sn217 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,1,1⟩],4⟩
theorem n217 : Phys.check 7 46 sn217=true := by
  decide +kernel

def sn218 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,8⟩,⟨0,0,1,1⟩],4⟩
theorem n218 : Phys.check 7 46 sn218=true := by
  decide +kernel

def sn219 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,8⟩,⟨0,0,1,1⟩],4⟩
theorem n219 : Phys.check 7 46 sn219=true := by
  decide +kernel

def sn214 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n214 : Phys.check 7 47 sn214=true := by
  have ks : children sn214=[sn215,sn216,sn217,sn218,sn219] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n215,n216,n217,n218,n219]

def sn220 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n220 : Phys.check 7 47 sn220=true := by
  decide +kernel

def sn213 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n213 : Phys.check 7 48 sn213=true := by
  have ks : children sn213=[sn214,sn220] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n214,n220]

def sn222 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],3⟩
theorem n222 : Phys.check 7 47 sn222=true := by
  decide +kernel

def sn223 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],4⟩
theorem n223 : Phys.check 7 47 sn223=true := by
  decide +kernel

def sn221 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩,⟨0,0,1,1⟩],3⟩
theorem n221 : Phys.check 7 48 sn221=true := by
  have ks : children sn221=[sn222,sn223] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n222,n223]

def sn224 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,5⟩,⟨0,0,1,1⟩],3⟩
theorem n224 : Phys.check 7 48 sn224=true := by
  decide +kernel

def sn227 : State := ⟨0,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],4⟩
theorem n227 : Phys.check 7 46 sn227=true := by
  decide +kernel

def sn228 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],4⟩
theorem n228 : Phys.check 7 46 sn228=true := by
  decide +kernel

def sn230 : State := ⟨1,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩,⟨0,0,1,1⟩],3⟩
theorem n230 : Phys.check 7 45 sn230=true := by
  decide +kernel

def sn231 : State := ⟨3,9,10,2,[⟨2,2,(-8)⟩,⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩,⟨0,0,1,1⟩],4⟩
theorem n231 : Phys.check 7 45 sn231=true := by
  decide +kernel

def sn229 : State := ⟨2,8,8,2,[⟨1,2,0⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩,⟨0,0,2,5⟩,⟨0,0,1,1⟩],3⟩
theorem n229 : Phys.check 7 46 sn229=true := by
  have ks : children sn229=[sn230,sn231] := rfl
  apply Phys.branchCertificate (f:=45) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n230,n231]

def sn226 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],3⟩
theorem n226 : Phys.check 7 47 sn226=true := by
  have ks : children sn226=[sn227,sn228,sn229] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n227,n228,n229]

def sn232 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],4⟩
theorem n232 : Phys.check 7 47 sn232=true := by
  decide +kernel

def sn225 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,0,1,1⟩],3⟩
theorem n225 : Phys.check 7 48 sn225=true := by
  have ks : children sn225=[sn226,sn232] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n226,n232]

def sn209 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n209 : Phys.check 7 49 sn209=true := by
  have ks : children sn209=[sn210,sn213,sn221,sn224,sn225] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n210,n213,n221,n224,n225]

def sn200 : State := ⟨0,4,4,2,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n200 : Phys.check 7 50 sn200=true := by
  have ks : children sn200=[sn201,sn209] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n201,n209]

def sn235 : State := ⟨0,6,5,2,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n235 : Phys.check 7 48 sn235=true := by
  decide +kernel

def sn236 : State := ⟨1,7,5,1,[⟨0,1,5⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n236 : Phys.check 7 48 sn236=true := by
  decide +kernel

def sn234 : State := ⟨0,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n234 : Phys.check 7 49 sn234=true := by
  have ks : children sn234=[sn235,sn236] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n235,n236]

def sn238 : State := ⟨1,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n238 : Phys.check 7 48 sn238=true := by
  decide +kernel

def sn239 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n239 : Phys.check 7 48 sn239=true := by
  decide +kernel

def sn241 : State := ⟨2,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n241 : Phys.check 7 47 sn241=true := by
  decide +kernel

def sn242 : State := ⟨4,8,10,1,[⟨3,1,(-14)⟩,⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n242 : Phys.check 7 47 sn242=true := by
  decide +kernel

def sn240 : State := ⟨3,7,7,1,[⟨2,1,(-7)⟩,⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n240 : Phys.check 7 48 sn240=true := by
  have ks : children sn240=[sn241,sn242] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n241,n242]

def sn237 : State := ⟨2,6,5,1,[⟨1,1,(-1)⟩,⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n237 : Phys.check 7 49 sn237=true := by
  have ks : children sn237=[sn238,sn239,sn240] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n238,n239,n240]

def sn233 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n233 : Phys.check 7 50 sn233=true := by
  have ks : children sn233=[sn234,sn237] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n234,n237]

def sn199 : State := ⟨0,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n199 : Phys.check 7 51 sn199=true := by
  have ks : children sn199=[sn200,sn233] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n200,n233]

def sn247 : State := ⟨0,6,7,3,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n247 : Phys.check 7 47 sn247=true := by
  decide +kernel

def sn248 : State := ⟨1,7,7,2,[⟨0,2,7⟩,⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n248 : Phys.check 7 47 sn248=true := by
  decide +kernel

def sn246 : State := ⟨0,6,7,2,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n246 : Phys.check 7 48 sn246=true := by
  have ks : children sn246=[sn247,sn248] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n247,n248]

def sn249 : State := ⟨1,7,7,1,[⟨0,1,7⟩,⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n249 : Phys.check 7 48 sn249=true := by
  decide +kernel

def sn245 : State := ⟨0,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n245 : Phys.check 7 49 sn245=true := by
  have ks : children sn245=[sn246,sn249] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n246,n249]

def sn250 : State := ⟨2,6,7,1,[⟨1,1,1⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n250 : Phys.check 7 49 sn250=true := by
  decide +kernel

def sn244 : State := ⟨1,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n244 : Phys.check 7 50 sn244=true := by
  have ks : children sn244=[sn245,sn250] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n245,n250]

def sn252 : State := ⟨2,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n252 : Phys.check 7 49 sn252=true := by
  decide +kernel

def sn253 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n253 : Phys.check 7 49 sn253=true := by
  decide +kernel

def sn255 : State := ⟨3,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n255 : Phys.check 7 48 sn255=true := by
  decide +kernel

def sn256 : State := ⟨5,7,13,1,[⟨4,1,(-15)⟩,⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n256 : Phys.check 7 48 sn256=true := by
  decide +kernel

def sn254 : State := ⟨4,6,9,1,[⟨3,1,(-9)⟩,⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n254 : Phys.check 7 49 sn254=true := by
  have ks : children sn254=[sn255,sn256] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n255,n256]

def sn251 : State := ⟨3,5,6,1,[⟨2,1,(-4)⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n251 : Phys.check 7 50 sn251=true := by
  have ks : children sn251=[sn252,sn253,sn254] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n252,n253,n254]

def sn243 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n243 : Phys.check 7 51 sn243=true := by
  have ks : children sn243=[sn244,sn251] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n244,n251]

def sn198 : State := ⟨1,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],1⟩
theorem n198 : Phys.check 7 52 sn198=true := by
  have ks : children sn198=[sn199,sn243] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n199,n243]

def sn262 : State := ⟨0,6,9,3,[⟨0,2,9⟩,⟨0,1,9⟩,⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],5⟩
theorem n262 : Phys.check 7 47 sn262=true := by
  decide +kernel

def sn263 : State := ⟨1,7,9,2,[⟨0,2,9⟩,⟨0,1,9⟩,⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n263 : Phys.check 7 47 sn263=true := by
  decide +kernel

def sn261 : State := ⟨0,6,9,2,[⟨0,1,9⟩,⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],4⟩
theorem n261 : Phys.check 7 48 sn261=true := by
  have ks : children sn261=[sn262,sn263] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n262,n263]

def sn264 : State := ⟨1,7,9,1,[⟨0,1,9⟩,⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n264 : Phys.check 7 48 sn264=true := by
  decide +kernel

def sn260 : State := ⟨0,6,9,1,[⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n260 : Phys.check 7 49 sn260=true := by
  have ks : children sn260=[sn261,sn264] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n261,n264]

def sn265 : State := ⟨2,6,9,1,[⟨1,1,3⟩,⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n265 : Phys.check 7 49 sn265=true := by
  decide +kernel

def sn259 : State := ⟨1,5,8,1,[⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n259 : Phys.check 7 50 sn259=true := by
  have ks : children sn259=[sn260,sn265] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n260,n265]

def sn266 : State := ⟨3,5,8,1,[⟨2,1,(-2)⟩,⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n266 : Phys.check 7 50 sn266=true := by
  decide +kernel

def sn258 : State := ⟨2,4,6,1,[⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n258 : Phys.check 7 51 sn258=true := by
  have ks : children sn258=[sn259,sn266] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n259,n266]

def sn267 : State := ⟨4,4,6,1,[⟨3,1,(-6)⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n267 : Phys.check 7 51 sn267=true := by
  decide +kernel

def sn257 : State := ⟨3,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n257 : Phys.check 7 52 sn257=true := by
  have ks : children sn257=[sn258,sn267] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n258,n267]

def sn197 : State := ⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],1⟩
theorem n197 : Phys.check 7 53 sn197=true := by
  have ks : children sn197=[sn198,sn257] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n198,n257]

end RecamanExcursionBand.Cert7

theorem recaman_seven_height_band_certificate_group_02 :
    RecamanExcursionBand.Phys.check 7 53 (⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 7 53 (⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],1⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert7.n146,RecamanExcursionBand.Cert7.n197⟩
