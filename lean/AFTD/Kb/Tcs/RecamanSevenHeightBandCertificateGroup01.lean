import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_seven_height_band_certificate_group_01

Topic: combinatorics   Node: 958a78d64fad

Provenance: helper lemma. OP-2872. Part of the width-seven certificate checked by the physical height-band transfer theorem.

The seven-height physical search accepts each displayed state with the stated remaining fuel. These states partition branches of the finite root check.
-/

namespace RecamanExcursionBand.Cert7
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn5 : State := ⟨0,0,0,5,[⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n5 : Phys.check 7 51 sn5=true := by
  decide +kernel

def sn6 : State := ⟨1,1,0,4,[⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n6 : Phys.check 7 51 sn6=true := by
  decide +kernel

def sn4 : State := ⟨0,0,0,4,[⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n4 : Phys.check 7 52 sn4=true := by
  have ks : children sn4=[sn5,sn6] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n5,n6]

def sn9 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n9 : Phys.check 7 50 sn9=true := by
  decide +kernel

def sn10 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n10 : Phys.check 7 50 sn10=true := by
  decide +kernel

def sn8 : State := ⟨0,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n8 : Phys.check 7 51 sn8=true := by
  have ks : children sn8=[sn9,sn10] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n9,n10]

def sn11 : State := ⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n11 : Phys.check 7 51 sn11=true := by
  decide +kernel

def sn15 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],5⟩
theorem n15 : Phys.check 7 48 sn15=true := by
  decide +kernel

def sn16 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n16 : Phys.check 7 48 sn16=true := by
  decide +kernel

def sn14 : State := ⟨0,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n14 : Phys.check 7 49 sn14=true := by
  have ks : children sn14=[sn15,sn16] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n15,n16]

def sn17 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n17 : Phys.check 7 49 sn17=true := by
  decide +kernel

def sn18 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,4⟩,⟨0,2,3,1⟩],3⟩
theorem n18 : Phys.check 7 49 sn18=true := by
  decide +kernel

def sn19 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,4⟩,⟨0,2,3,1⟩],3⟩
theorem n19 : Phys.check 7 49 sn19=true := by
  decide +kernel

def sn13 : State := ⟨1,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],3⟩
theorem n13 : Phys.check 7 50 sn13=true := by
  have ks : children sn13=[sn14,sn17,sn18,sn19] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n14,n17,n18,n19]

def sn20 : State := ⟨3,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n20 : Phys.check 7 50 sn20=true := by
  decide +kernel

def sn12 : State := ⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],3⟩
theorem n12 : Phys.check 7 51 sn12=true := by
  have ks : children sn12=[sn13,sn20] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n13,n20]

def sn7 : State := ⟨1,1,0,3,[⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n7 : Phys.check 7 52 sn7=true := by
  have ks : children sn7=[sn8,sn11,sn12] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n8,n11,n12]

def sn3 : State := ⟨0,0,0,3,[⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n3 : Phys.check 7 53 sn3=true := by
  have ks : children sn3=[sn4,sn7] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n4,n7]

def sn24 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n24 : Phys.check 7 50 sn24=true := by
  decide +kernel

def sn26 : State := ⟨0,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n26 : Phys.check 7 49 sn26=true := by
  decide +kernel

def sn27 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n27 : Phys.check 7 49 sn27=true := by
  decide +kernel

def sn28 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n28 : Phys.check 7 49 sn28=true := by
  decide +kernel

def sn29 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩],4⟩
theorem n29 : Phys.check 7 49 sn29=true := by
  decide +kernel

def sn30 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n30 : Phys.check 7 49 sn30=true := by
  decide +kernel

def sn25 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n25 : Phys.check 7 50 sn25=true := by
  have ks : children sn25=[sn26,sn27,sn28,sn29,sn30] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n26,n27,n28,n29,n30]

def sn23 : State := ⟨0,2,1,3,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n23 : Phys.check 7 51 sn23=true := by
  have ks : children sn23=[sn24,sn25] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n24,n25]

def sn32 : State := ⟨0,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n32 : Phys.check 7 50 sn32=true := by
  decide +kernel

def sn34 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n34 : Phys.check 7 49 sn34=true := by
  decide +kernel

def sn35 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n35 : Phys.check 7 49 sn35=true := by
  decide +kernel

def sn37 : State := ⟨2,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n37 : Phys.check 7 48 sn37=true := by
  decide +kernel

def sn38 : State := ⟨4,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n38 : Phys.check 7 48 sn38=true := by
  decide +kernel

def sn36 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n36 : Phys.check 7 49 sn36=true := by
  have ks : children sn36=[sn37,sn38] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n37,n38]

def sn33 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n33 : Phys.check 7 50 sn33=true := by
  have ks : children sn33=[sn34,sn35,sn36] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n34,n35,n36]

def sn39 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩],3⟩
theorem n39 : Phys.check 7 50 sn39=true := by
  decide +kernel

def sn41 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n41 : Phys.check 7 49 sn41=true := by
  decide +kernel

def sn42 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],4⟩
theorem n42 : Phys.check 7 49 sn42=true := by
  decide +kernel

def sn43 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n43 : Phys.check 7 49 sn43=true := by
  decide +kernel

def sn40 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n40 : Phys.check 7 50 sn40=true := by
  have ks : children sn40=[sn41,sn42,sn43] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n41,n42,n43]

def sn31 : State := ⟨1,3,1,2,[⟨0,2,1⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n31 : Phys.check 7 51 sn31=true := by
  have ks : children sn31=[sn32,sn33,sn39,sn40] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n32,n33,n39,n40]

def sn22 : State := ⟨0,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n22 : Phys.check 7 52 sn22=true := by
  have ks : children sn22=[sn23,sn31] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n23,n31]

def sn46 : State := ⟨0,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n46 : Phys.check 7 50 sn46=true := by
  decide +kernel

def sn47 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n47 : Phys.check 7 50 sn47=true := by
  decide +kernel

def sn50 : State := ⟨0,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n50 : Phys.check 7 48 sn50=true := by
  decide +kernel

def sn51 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n51 : Phys.check 7 48 sn51=true := by
  decide +kernel

def sn52 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩,⟨0,1,2,4⟩],3⟩
theorem n52 : Phys.check 7 48 sn52=true := by
  decide +kernel

def sn49 : State := ⟨1,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],3⟩
theorem n49 : Phys.check 7 49 sn49=true := by
  have ks : children sn49=[sn50,sn51,sn52] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n50,n51,n52]

def sn53 : State := ⟨3,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],4⟩
theorem n53 : Phys.check 7 49 sn53=true := by
  decide +kernel

def sn48 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,4⟩],3⟩
theorem n48 : Phys.check 7 50 sn48=true := by
  have ks : children sn48=[sn49,sn53] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n49,n53]

def sn54 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩],3⟩
theorem n54 : Phys.check 7 50 sn54=true := by
  decide +kernel

def sn45 : State := ⟨1,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n45 : Phys.check 7 51 sn45=true := by
  have ks : children sn45=[sn46,sn47,sn48,sn54] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n46,n47,n48,n54]

def sn55 : State := ⟨3,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n55 : Phys.check 7 51 sn55=true := by
  decide +kernel

def sn44 : State := ⟨2,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n44 : Phys.check 7 52 sn44=true := by
  have ks : children sn44=[sn45,sn55] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n45,n55]

def sn60 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n60 : Phys.check 7 48 sn60=true := by
  decide +kernel

def sn62 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n62 : Phys.check 7 47 sn62=true := by
  decide +kernel

def sn63 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n63 : Phys.check 7 47 sn63=true := by
  decide +kernel

def sn64 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩,⟨0,1,2,1⟩],4⟩
theorem n64 : Phys.check 7 47 sn64=true := by
  decide +kernel

def sn65 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,5⟩,⟨0,1,2,1⟩],4⟩
theorem n65 : Phys.check 7 47 sn65=true := by
  decide +kernel

def sn66 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩,⟨0,1,2,1⟩],4⟩
theorem n66 : Phys.check 7 47 sn66=true := by
  decide +kernel

def sn67 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,1,2,1⟩],4⟩
theorem n67 : Phys.check 7 47 sn67=true := by
  decide +kernel

def sn61 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n61 : Phys.check 7 48 sn61=true := by
  have ks : children sn61=[sn62,sn63,sn64,sn65,sn66,sn67] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n62,n63,n64,n65,n66,n67]

def sn59 : State := ⟨0,4,4,3,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n59 : Phys.check 7 49 sn59=true := by
  have ks : children sn59=[sn60,sn61] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n60,n61]

def sn69 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n69 : Phys.check 7 48 sn69=true := by
  decide +kernel

def sn70 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n70 : Phys.check 7 48 sn70=true := by
  decide +kernel

def sn72 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n72 : Phys.check 7 47 sn72=true := by
  decide +kernel

def sn73 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n73 : Phys.check 7 47 sn73=true := by
  decide +kernel

def sn75 : State := ⟨2,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n75 : Phys.check 7 46 sn75=true := by
  decide +kernel

def sn76 : State := ⟨4,8,10,2,[⟨3,2,(-14)⟩,⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n76 : Phys.check 7 46 sn76=true := by
  decide +kernel

def sn74 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n74 : Phys.check 7 47 sn74=true := by
  have ks : children sn74=[sn75,sn76] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n75,n76]

def sn71 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n71 : Phys.check 7 48 sn71=true := by
  have ks : children sn71=[sn72,sn73,sn74] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n72,n73,n74]

def sn68 : State := ⟨1,5,4,2,[⟨0,2,4⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n68 : Phys.check 7 49 sn68=true := by
  have ks : children sn68=[sn69,sn70,sn71] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n69,n70,n71]

def sn58 : State := ⟨0,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n58 : Phys.check 7 50 sn58=true := by
  have ks : children sn58=[sn59,sn68] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n59,n68]

def sn79 : State := ⟨0,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n79 : Phys.check 7 48 sn79=true := by
  decide +kernel

def sn80 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n80 : Phys.check 7 48 sn80=true := by
  decide +kernel

def sn81 : State := ⟨2,6,7,2,[⟨1,2,1⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,7⟩,⟨0,1,2,1⟩],3⟩
theorem n81 : Phys.check 7 48 sn81=true := by
  decide +kernel

def sn78 : State := ⟨1,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n78 : Phys.check 7 49 sn78=true := by
  have ks : children sn78=[sn79,sn80,sn81] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n79,n80,n81]

def sn83 : State := ⟨2,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n83 : Phys.check 7 48 sn83=true := by
  decide +kernel

def sn84 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n84 : Phys.check 7 48 sn84=true := by
  decide +kernel

def sn85 : State := ⟨4,6,9,2,[⟨3,2,(-9)⟩,⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n85 : Phys.check 7 48 sn85=true := by
  decide +kernel

def sn82 : State := ⟨3,5,6,2,[⟨2,2,(-4)⟩,⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n82 : Phys.check 7 49 sn82=true := by
  have ks : children sn82=[sn83,sn84,sn85] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n83,n84,n85]

def sn77 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n77 : Phys.check 7 50 sn77=true := by
  have ks : children sn77=[sn78,sn82] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n78,n82]

def sn86 : State := ⟨2,4,4,2,[⟨1,2,0⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,4⟩,⟨0,1,2,1⟩],2⟩
theorem n86 : Phys.check 7 50 sn86=true := by
  decide +kernel

def sn57 : State := ⟨1,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],2⟩
theorem n57 : Phys.check 7 51 sn57=true := by
  have ks : children sn57=[sn58,sn77,sn86] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n58,n77,n86]

def sn90 : State := ⟨0,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n90 : Phys.check 7 48 sn90=true := by
  decide +kernel

def sn91 : State := ⟨2,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n91 : Phys.check 7 48 sn91=true := by
  decide +kernel

def sn92 : State := ⟨2,6,9,2,[⟨1,2,3⟩,⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,9⟩,⟨0,1,2,1⟩],3⟩
theorem n92 : Phys.check 7 48 sn92=true := by
  decide +kernel

def sn89 : State := ⟨1,5,8,2,[⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n89 : Phys.check 7 49 sn89=true := by
  have ks : children sn89=[sn90,sn91,sn92] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n90,n91,n92]

def sn93 : State := ⟨3,5,8,2,[⟨2,2,(-2)⟩,⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n93 : Phys.check 7 49 sn93=true := by
  decide +kernel

def sn88 : State := ⟨2,4,6,2,[⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n88 : Phys.check 7 50 sn88=true := by
  have ks : children sn88=[sn89,sn93] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n89,n93]

def sn94 : State := ⟨4,4,6,2,[⟨3,2,(-6)⟩,⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n94 : Phys.check 7 50 sn94=true := by
  decide +kernel

def sn87 : State := ⟨3,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n87 : Phys.check 7 51 sn87=true := by
  have ks : children sn87=[sn88,sn94] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n88,n94]

def sn56 : State := ⟨2,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],2⟩
theorem n56 : Phys.check 7 52 sn56=true := by
  have ks : children sn56=[sn57,sn87] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n57,n87]

def sn21 : State := ⟨1,1,0,2,[⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n21 : Phys.check 7 53 sn21=true := by
  have ks : children sn21=[sn22,sn44,sn56] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n22,n44,n56]

def sn2 : State := ⟨0,0,0,2,[⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n2 : Phys.check 7 54 sn2=true := by
  have ks : children sn2=[sn3,sn21] := rfl
  apply Phys.branchCertificate (f:=53) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3,n21]

def sn99 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n99 : Phys.check 7 50 sn99=true := by
  decide +kernel

def sn101 : State := ⟨0,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n101 : Phys.check 7 49 sn101=true := by
  decide +kernel

def sn102 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n102 : Phys.check 7 49 sn102=true := by
  decide +kernel

def sn103 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,1⟩],4⟩
theorem n103 : Phys.check 7 49 sn103=true := by
  decide +kernel

def sn104 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n104 : Phys.check 7 49 sn104=true := by
  decide +kernel

def sn100 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n100 : Phys.check 7 50 sn100=true := by
  have ks : children sn100=[sn101,sn102,sn103,sn104] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n101,n102,n103,n104]

def sn98 : State := ⟨0,2,1,3,[⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n98 : Phys.check 7 51 sn98=true := by
  have ks : children sn98=[sn99,sn100] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n99,n100]

def sn106 : State := ⟨0,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n106 : Phys.check 7 50 sn106=true := by
  decide +kernel

def sn108 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n108 : Phys.check 7 49 sn108=true := by
  decide +kernel

def sn109 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n109 : Phys.check 7 49 sn109=true := by
  decide +kernel

def sn107 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n107 : Phys.check 7 50 sn107=true := by
  have ks : children sn107=[sn108,sn109] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n108,n109]

def sn112 : State := ⟨0,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n112 : Phys.check 7 48 sn112=true := by
  decide +kernel

def sn113 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n113 : Phys.check 7 48 sn113=true := by
  decide +kernel

def sn115 : State := ⟨1,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n115 : Phys.check 7 47 sn115=true := by
  decide +kernel

def sn116 : State := ⟨3,7,7,2,[⟨2,2,(-7)⟩,⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],4⟩
theorem n116 : Phys.check 7 47 sn116=true := by
  decide +kernel

def sn114 : State := ⟨2,6,5,2,[⟨1,2,(-1)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,5⟩,⟨0,1,2,1⟩],3⟩
theorem n114 : Phys.check 7 48 sn114=true := by
  have ks : children sn114=[sn115,sn116] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n115,n116]

def sn111 : State := ⟨1,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n111 : Phys.check 7 49 sn111=true := by
  have ks : children sn111=[sn112,sn113,sn114] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n112,n113,n114]

def sn119 : State := ⟨1,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n119 : Phys.check 7 47 sn119=true := by
  decide +kernel

def sn120 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n120 : Phys.check 7 47 sn120=true := by
  decide +kernel

def sn121 : State := ⟨3,7,9,2,[⟨2,2,(-5)⟩,⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨1,1,2,3⟩,⟨0,1,2,1⟩],4⟩
theorem n121 : Phys.check 7 47 sn121=true := by
  decide +kernel

def sn118 : State := ⟨2,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n118 : Phys.check 7 48 sn118=true := by
  have ks : children sn118=[sn119,sn120,sn121] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n119,n120,n121]

def sn122 : State := ⟨4,6,7,2,[⟨3,2,(-11)⟩,⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],5⟩
theorem n122 : Phys.check 7 48 sn122=true := by
  decide +kernel

def sn117 : State := ⟨3,5,4,2,[⟨2,2,(-6)⟩,⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],4⟩
theorem n117 : Phys.check 7 49 sn117=true := by
  have ks : children sn117=[sn118,sn122] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n118,n122]

def sn110 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n110 : Phys.check 7 50 sn110=true := by
  have ks : children sn110=[sn111,sn117] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n111,n117]

def sn123 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,2⟩],3⟩
theorem n123 : Phys.check 7 50 sn123=true := by
  decide +kernel

def sn124 : State := ⟨2,4,2,2,[⟨1,2,(-2)⟩,⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,2,2⟩],3⟩
theorem n124 : Phys.check 7 50 sn124=true := by
  decide +kernel

def sn105 : State := ⟨1,3,1,2,[⟨0,2,1⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n105 : Phys.check 7 51 sn105=true := by
  have ks : children sn105=[sn106,sn107,sn110,sn123,sn124] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n106,n107,n110,n123,n124]

def sn97 : State := ⟨0,2,1,2,[⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n97 : Phys.check 7 52 sn97=true := by
  have ks : children sn97=[sn98,sn105] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n98,n105]

def sn127 : State := ⟨0,4,2,2,[⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n127 : Phys.check 7 50 sn127=true := by
  decide +kernel

def sn129 : State := ⟨0,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n129 : Phys.check 7 49 sn129=true := by
  decide +kernel

def sn130 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n130 : Phys.check 7 49 sn130=true := by
  decide +kernel

def sn131 : State := ⟨2,6,3,1,[⟨1,1,(-3)⟩,⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,3⟩],3⟩
theorem n131 : Phys.check 7 49 sn131=true := by
  decide +kernel

def sn128 : State := ⟨1,5,2,1,[⟨0,1,2⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n128 : Phys.check 7 50 sn128=true := by
  have ks : children sn128=[sn129,sn130,sn131] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n129,n130,n131]

def sn126 : State := ⟨0,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n126 : Phys.check 7 51 sn126=true := by
  have ks : children sn126=[sn127,sn128] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n127,n128]

def sn133 : State := ⟨1,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n133 : Phys.check 7 50 sn133=true := by
  decide +kernel

def sn134 : State := ⟨3,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n134 : Phys.check 7 50 sn134=true := by
  decide +kernel

def sn139 : State := ⟨0,8,10,2,[⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n139 : Phys.check 7 46 sn139=true := by
  decide +kernel

def sn140 : State := ⟨1,9,10,1,[⟨0,1,10⟩,⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n140 : Phys.check 7 46 sn140=true := by
  decide +kernel

def sn138 : State := ⟨0,8,10,1,[⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n138 : Phys.check 7 47 sn138=true := by
  have ks : children sn138=[sn139,sn140] := rfl
  apply Phys.branchCertificate (f:=46) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n139,n140]

def sn141 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n141 : Phys.check 7 47 sn141=true := by
  decide +kernel

def sn142 : State := ⟨2,8,10,1,[⟨1,1,2⟩,⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,10⟩],3⟩
theorem n142 : Phys.check 7 47 sn142=true := by
  decide +kernel

def sn137 : State := ⟨1,7,9,1,[⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n137 : Phys.check 7 48 sn137=true := by
  have ks : children sn137=[sn138,sn141,sn142] := rfl
  apply Phys.branchCertificate (f:=47) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n138,n141,n142]

def sn143 : State := ⟨3,7,9,1,[⟨2,1,(-5)⟩,⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n143 : Phys.check 7 48 sn143=true := by
  decide +kernel

def sn136 : State := ⟨2,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n136 : Phys.check 7 49 sn136=true := by
  have ks : children sn136=[sn137,sn143] := rfl
  apply Phys.branchCertificate (f:=48) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n137,n143]

def sn144 : State := ⟨4,6,7,1,[⟨3,1,(-11)⟩,⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n144 : Phys.check 7 49 sn144=true := by
  decide +kernel

def sn135 : State := ⟨3,5,4,1,[⟨2,1,(-6)⟩,⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n135 : Phys.check 7 50 sn135=true := by
  have ks : children sn135=[sn136,sn144] := rfl
  apply Phys.branchCertificate (f:=49) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n136,n144]

def sn132 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n132 : Phys.check 7 51 sn132=true := by
  have ks : children sn132=[sn133,sn134,sn135] := rfl
  apply Phys.branchCertificate (f:=50) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n133,n134,n135]

def sn145 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],2⟩
theorem n145 : Phys.check 7 51 sn145=true := by
  decide +kernel

def sn125 : State := ⟨1,3,1,1,[⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n125 : Phys.check 7 52 sn125=true := by
  have ks : children sn125=[sn126,sn132,sn145] := rfl
  apply Phys.branchCertificate (f:=51) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n126,n132,n145]

def sn96 : State := ⟨0,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n96 : Phys.check 7 53 sn96=true := by
  have ks : children sn96=[sn97,sn125] := rfl
  apply Phys.branchCertificate (f:=52) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n97,n125]

end RecamanExcursionBand.Cert7

theorem recaman_seven_height_band_certificate_group_01 :
    RecamanExcursionBand.Phys.check 7 54 (⟨0,0,0,2,[⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 7 53 (⟨0,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert7.n2,RecamanExcursionBand.Cert7.n96⟩
