import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity

/-!
# recaman_eight_height_band_certificate_group_01

Topic: combinatorics   Node: 3aca58a4af85

Provenance: helper lemma. OP-2872. Finite root verification for the eight-height band; experiment 56733. Exact initial transitions: floor excursion, floor excursion, floor excursion, floor excursion / floor excursion, floor excursion, floor excursion, ordinary rise, descent / floor excursion, floor excursion, floor excursion, ordinary rise, ordinary rise.

In the eight-height first-crossing tree, all continuations of the displayed states are safe with the displayed remaining fuel. Each state records the current height, time, area, excursion epoch, visits, recorded losses and budget used.
-/

namespace RecamanExcursionBand.Cert8
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn6 : State := ⟨0,0,0,6,[⟨0,5,0⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n6 : Phys.check 8 74 sn6=true := by
  decide +kernel

def sn8 : State := ⟨0,2,1,5,[⟨1,5,(-1)⟩,⟨0,5,0⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n8 : Phys.check 8 73 sn8=true := by
  decide +kernel

def sn9 : State := ⟨2,2,1,5,[⟨1,5,(-1)⟩,⟨0,5,0⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n9 : Phys.check 8 73 sn9=true := by
  decide +kernel

def sn10 : State := ⟨2,2,1,5,[⟨1,5,(-1)⟩,⟨0,5,0⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,4,5,1⟩],5⟩
theorem n10 : Phys.check 8 73 sn10=true := by
  decide +kernel

def sn7 : State := ⟨1,1,0,5,[⟨0,5,0⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n7 : Phys.check 8 74 sn7=true := by
  have ks : children sn7=[sn8,sn9,sn10] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n8,n9,n10]

def sn5 : State := ⟨0,0,0,5,[⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n5 : Phys.check 8 75 sn5=true := by
  have ks : children sn5=[sn6,sn7] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n6,n7]

def sn13 : State := ⟨0,2,1,5,[⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n13 : Phys.check 8 73 sn13=true := by
  decide +kernel

def sn15 : State := ⟨0,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n15 : Phys.check 8 72 sn15=true := by
  decide +kernel

def sn16 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n16 : Phys.check 8 72 sn16=true := by
  decide +kernel

def sn17 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,2⟩],5⟩
theorem n17 : Phys.check 8 72 sn17=true := by
  decide +kernel

def sn19 : State := ⟨1,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],5⟩
theorem n19 : Phys.check 8 71 sn19=true := by
  decide +kernel

def sn20 : State := ⟨3,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],6⟩
theorem n20 : Phys.check 8 71 sn20=true := by
  decide +kernel

def sn21 : State := ⟨3,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],5⟩
theorem n21 : Phys.check 8 71 sn21=true := by
  decide +kernel

def sn18 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],5⟩
theorem n18 : Phys.check 8 72 sn18=true := by
  have ks : children sn18=[sn19,sn20,sn21] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n19,n20,n21]

def sn14 : State := ⟨1,3,1,4,[⟨0,4,1⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n14 : Phys.check 8 73 sn14=true := by
  have ks : children sn14=[sn15,sn16,sn17,sn18] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n15,n16,n17,n18]

def sn12 : State := ⟨0,2,1,4,[⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n12 : Phys.check 8 74 sn12=true := by
  have ks : children sn12=[sn13,sn14] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n13,n14]

def sn24 : State := ⟨0,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n24 : Phys.check 8 72 sn24=true := by
  decide +kernel

def sn25 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n25 : Phys.check 8 72 sn25=true := by
  decide +kernel

def sn26 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,4⟩],5⟩
theorem n26 : Phys.check 8 72 sn26=true := by
  decide +kernel

def sn27 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,4⟩],5⟩
theorem n27 : Phys.check 8 72 sn27=true := by
  decide +kernel

def sn28 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,4⟩],5⟩
theorem n28 : Phys.check 8 72 sn28=true := by
  decide +kernel

def sn29 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,4⟩],5⟩
theorem n29 : Phys.check 8 72 sn29=true := by
  decide +kernel

def sn23 : State := ⟨1,3,3,4,[⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n23 : Phys.check 8 73 sn23=true := by
  have ks : children sn23=[sn24,sn25,sn26,sn27,sn28,sn29] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n24,n25,n26,n27,n28,n29]

def sn30 : State := ⟨3,3,3,4,[⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n30 : Phys.check 8 73 sn30=true := by
  decide +kernel

def sn22 : State := ⟨2,2,1,4,[⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n22 : Phys.check 8 74 sn22=true := by
  have ks : children sn22=[sn23,sn30] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n23,n30]

def sn34 : State := ⟨0,4,4,5,[⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n34 : Phys.check 8 71 sn34=true := by
  decide +kernel

def sn36 : State := ⟨0,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n36 : Phys.check 8 70 sn36=true := by
  decide +kernel

def sn37 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n37 : Phys.check 8 70 sn37=true := by
  decide +kernel

def sn39 : State := ⟨1,7,7,4,[⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n39 : Phys.check 8 69 sn39=true := by
  decide +kernel

def sn40 : State := ⟨3,7,7,4,[⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],6⟩
theorem n40 : Phys.check 8 69 sn40=true := by
  decide +kernel

def sn42 : State := ⟨2,8,10,4,[⟨3,4,(-14)⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n42 : Phys.check 8 68 sn42=true := by
  decide +kernel

def sn43 : State := ⟨4,8,10,4,[⟨3,4,(-14)⟩,⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],6⟩
theorem n43 : Phys.check 8 68 sn43=true := by
  decide +kernel

def sn41 : State := ⟨3,7,7,4,[⟨2,4,(-7)⟩,⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n41 : Phys.check 8 69 sn41=true := by
  have ks : children sn41=[sn42,sn43] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n42,n43]

def sn38 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n38 : Phys.check 8 70 sn38=true := by
  have ks : children sn38=[sn39,sn40,sn41] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n39,n40,n41]

def sn44 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n44 : Phys.check 8 70 sn44=true := by
  decide +kernel

def sn45 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n45 : Phys.check 8 70 sn45=true := by
  decide +kernel

def sn35 : State := ⟨1,5,4,4,[⟨0,4,4⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n35 : Phys.check 8 71 sn35=true := by
  have ks : children sn35=[sn36,sn37,sn38,sn44,sn45] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n36,n37,n38,n44,n45]

def sn33 : State := ⟨0,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n33 : Phys.check 8 72 sn33=true := by
  have ks : children sn33=[sn34,sn35] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n34,n35]

def sn47 : State := ⟨1,5,6,4,[⟨2,4,(-4)⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n47 : Phys.check 8 71 sn47=true := by
  decide +kernel

def sn48 : State := ⟨3,5,6,4,[⟨2,4,(-4)⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n48 : Phys.check 8 71 sn48=true := by
  decide +kernel

def sn46 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n46 : Phys.check 8 72 sn46=true := by
  have ks : children sn46=[sn47,sn48] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n47,n48]

def sn49 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,4⟩,⟨0,3,4,1⟩],4⟩
theorem n49 : Phys.check 8 72 sn49=true := by
  decide +kernel

def sn50 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,4⟩,⟨0,3,4,1⟩],4⟩
theorem n50 : Phys.check 8 72 sn50=true := by
  decide +kernel

def sn52 : State := ⟨1,5,6,4,[⟨2,4,(-4)⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,4⟩,⟨0,3,4,1⟩],4⟩
theorem n52 : Phys.check 8 71 sn52=true := by
  decide +kernel

def sn53 : State := ⟨3,5,6,4,[⟨2,4,(-4)⟩,⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,4⟩,⟨0,3,4,1⟩],5⟩
theorem n53 : Phys.check 8 71 sn53=true := by
  decide +kernel

def sn51 : State := ⟨2,4,4,4,[⟨1,4,0⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,4⟩,⟨0,3,4,1⟩],4⟩
theorem n51 : Phys.check 8 72 sn51=true := by
  have ks : children sn51=[sn52,sn53] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n52,n53]

def sn32 : State := ⟨1,3,3,4,[⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],4⟩
theorem n32 : Phys.check 8 73 sn32=true := by
  have ks : children sn32=[sn33,sn46,sn49,sn50,sn51] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n33,n46,n49,n50,n51]

def sn55 : State := ⟨2,4,6,4,[⟨3,4,(-6)⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n55 : Phys.check 8 72 sn55=true := by
  decide +kernel

def sn56 : State := ⟨4,4,6,4,[⟨3,4,(-6)⟩,⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n56 : Phys.check 8 72 sn56=true := by
  decide +kernel

def sn54 : State := ⟨3,3,3,4,[⟨2,4,(-3)⟩,⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n54 : Phys.check 8 73 sn54=true := by
  have ks : children sn54=[sn55,sn56] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n55,n56]

def sn31 : State := ⟨2,2,1,4,[⟨1,4,(-1)⟩,⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],4⟩
theorem n31 : Phys.check 8 74 sn31=true := by
  have ks : children sn31=[sn32,sn54] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n32,n54]

def sn11 : State := ⟨1,1,0,4,[⟨0,4,0⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n11 : Phys.check 8 75 sn11=true := by
  have ks : children sn11=[sn12,sn22,sn31] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n12,n22,n31]

def sn4 : State := ⟨0,0,0,4,[⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n4 : Phys.check 8 76 sn4=true := by
  have ks : children sn4=[sn5,sn11] := rfl
  apply Phys.branchCertificate (f:=75) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n5,n11]

def sn60 : State := ⟨0,2,1,5,[⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n60 : Phys.check 8 73 sn60=true := by
  decide +kernel

def sn62 : State := ⟨0,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n62 : Phys.check 8 72 sn62=true := by
  decide +kernel

def sn63 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n63 : Phys.check 8 72 sn63=true := by
  decide +kernel

def sn66 : State := ⟨0,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n66 : Phys.check 8 70 sn66=true := by
  decide +kernel

def sn67 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n67 : Phys.check 8 70 sn67=true := by
  decide +kernel

def sn68 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n68 : Phys.check 8 70 sn68=true := by
  decide +kernel

def sn69 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n69 : Phys.check 8 70 sn69=true := by
  decide +kernel

def sn70 : State := ⟨2,6,5,4,[⟨1,4,(-1)⟩,⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,4,5⟩,⟨0,3,4,1⟩],5⟩
theorem n70 : Phys.check 8 70 sn70=true := by
  decide +kernel

def sn65 : State := ⟨1,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n65 : Phys.check 8 71 sn65=true := by
  have ks : children sn65=[sn66,sn67,sn68,sn69,sn70] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n66,n67,n68,n69,n70]

def sn71 : State := ⟨3,5,4,4,[⟨2,4,(-6)⟩,⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],6⟩
theorem n71 : Phys.check 8 71 sn71=true := by
  decide +kernel

def sn64 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,1⟩],5⟩
theorem n64 : Phys.check 8 72 sn64=true := by
  have ks : children sn64=[sn65,sn71] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n65,n71]

def sn72 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,3,4,2⟩],5⟩
theorem n72 : Phys.check 8 72 sn72=true := by
  decide +kernel

def sn73 : State := ⟨2,4,2,4,[⟨1,4,(-2)⟩,⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,4,2⟩],5⟩
theorem n73 : Phys.check 8 72 sn73=true := by
  decide +kernel

def sn61 : State := ⟨1,3,1,4,[⟨0,4,1⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n61 : Phys.check 8 73 sn61=true := by
  have ks : children sn61=[sn62,sn63,sn64,sn72,sn73] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n62,n63,n64,n72,n73]

def sn59 : State := ⟨0,2,1,4,[⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n59 : Phys.check 8 74 sn59=true := by
  have ks : children sn59=[sn60,sn61] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n60,n61]

def sn76 : State := ⟨0,4,2,4,[⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n76 : Phys.check 8 72 sn76=true := by
  decide +kernel

def sn77 : State := ⟨1,5,2,3,[⟨0,3,2⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n77 : Phys.check 8 72 sn77=true := by
  decide +kernel

def sn75 : State := ⟨0,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n75 : Phys.check 8 73 sn75=true := by
  have ks : children sn75=[sn76,sn77] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n76,n77]

def sn79 : State := ⟨1,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n79 : Phys.check 8 72 sn79=true := by
  decide +kernel

def sn80 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n80 : Phys.check 8 72 sn80=true := by
  decide +kernel

def sn84 : State := ⟨0,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n84 : Phys.check 8 69 sn84=true := by
  decide +kernel

def sn85 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n85 : Phys.check 8 69 sn85=true := by
  decide +kernel

def sn86 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,10⟩],5⟩
theorem n86 : Phys.check 8 69 sn86=true := by
  decide +kernel

def sn87 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,10⟩],5⟩
theorem n87 : Phys.check 8 69 sn87=true := by
  decide +kernel

def sn88 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,10⟩],5⟩
theorem n88 : Phys.check 8 69 sn88=true := by
  decide +kernel

def sn83 : State := ⟨1,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n83 : Phys.check 8 70 sn83=true := by
  have ks : children sn83=[sn84,sn85,sn86,sn87,sn88] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n84,n85,n86,n87,n88]

def sn89 : State := ⟨3,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n89 : Phys.check 8 70 sn89=true := by
  decide +kernel

def sn82 : State := ⟨2,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n82 : Phys.check 8 71 sn82=true := by
  have ks : children sn82=[sn83,sn89] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n83,n89]

def sn90 : State := ⟨4,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n90 : Phys.check 8 71 sn90=true := by
  decide +kernel

def sn81 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n81 : Phys.check 8 72 sn81=true := by
  have ks : children sn81=[sn82,sn90] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n82,n90]

def sn78 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n78 : Phys.check 8 73 sn78=true := by
  have ks : children sn78=[sn79,sn80,sn81] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n79,n80,n81]

def sn91 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,2⟩],4⟩
theorem n91 : Phys.check 8 73 sn91=true := by
  decide +kernel

def sn94 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n94 : Phys.check 8 71 sn94=true := by
  decide +kernel

def sn95 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n95 : Phys.check 8 71 sn95=true := by
  decide +kernel

def sn96 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩,⟨0,1,3,2⟩],4⟩
theorem n96 : Phys.check 8 71 sn96=true := by
  decide +kernel

def sn93 : State := ⟨1,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n93 : Phys.check 8 72 sn93=true := by
  have ks : children sn93=[sn94,sn95,sn96] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n94,n95,n96]

def sn97 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n97 : Phys.check 8 72 sn97=true := by
  decide +kernel

def sn102 : State := ⟨0,8,10,4,[⟨0,3,10⟩,⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],6⟩
theorem n102 : Phys.check 8 68 sn102=true := by
  decide +kernel

def sn103 : State := ⟨1,9,10,3,[⟨0,3,10⟩,⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n103 : Phys.check 8 68 sn103=true := by
  decide +kernel

def sn101 : State := ⟨0,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n101 : Phys.check 8 69 sn101=true := by
  have ks : children sn101=[sn102,sn103] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n102,n103]

def sn104 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n104 : Phys.check 8 69 sn104=true := by
  decide +kernel

def sn105 : State := ⟨2,8,10,3,[⟨1,3,2⟩,⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,10⟩,⟨0,1,3,2⟩],4⟩
theorem n105 : Phys.check 8 69 sn105=true := by
  decide +kernel

def sn100 : State := ⟨1,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n100 : Phys.check 8 70 sn100=true := by
  have ks : children sn100=[sn101,sn104,sn105] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n101,n104,n105]

def sn106 : State := ⟨3,7,9,3,[⟨2,3,(-5)⟩,⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n106 : Phys.check 8 70 sn106=true := by
  decide +kernel

def sn99 : State := ⟨2,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n99 : Phys.check 8 71 sn99=true := by
  have ks : children sn99=[sn100,sn106] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n100,n106]

def sn107 : State := ⟨4,6,7,3,[⟨3,3,(-11)⟩,⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],5⟩
theorem n107 : Phys.check 8 71 sn107=true := by
  decide +kernel

def sn98 : State := ⟨3,5,4,3,[⟨2,3,(-6)⟩,⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n98 : Phys.check 8 72 sn98=true := by
  have ks : children sn98=[sn99,sn107] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n99,n107]

def sn92 : State := ⟨2,4,2,3,[⟨1,3,(-2)⟩,⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,2⟩],4⟩
theorem n92 : Phys.check 8 73 sn92=true := by
  have ks : children sn92=[sn93,sn97,sn98] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n93,n97,n98]

def sn74 : State := ⟨1,3,1,3,[⟨0,3,1⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n74 : Phys.check 8 74 sn74=true := by
  have ks : children sn74=[sn75,sn78,sn91,sn92] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n75,n78,n91,n92]

def sn58 : State := ⟨0,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n58 : Phys.check 8 75 sn58=true := by
  have ks : children sn58=[sn59,sn74] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n59,n74]

def sn111 : State := ⟨0,4,4,4,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n111 : Phys.check 8 72 sn111=true := by
  decide +kernel

def sn113 : State := ⟨0,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n113 : Phys.check 8 71 sn113=true := by
  decide +kernel

def sn114 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n114 : Phys.check 8 71 sn114=true := by
  decide +kernel

def sn115 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,5⟩],5⟩
theorem n115 : Phys.check 8 71 sn115=true := by
  decide +kernel

def sn116 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,5⟩],5⟩
theorem n116 : Phys.check 8 71 sn116=true := by
  decide +kernel

def sn117 : State := ⟨2,6,5,3,[⟨1,3,(-1)⟩,⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,5⟩],5⟩
theorem n117 : Phys.check 8 71 sn117=true := by
  decide +kernel

def sn112 : State := ⟨1,5,4,3,[⟨0,3,4⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n112 : Phys.check 8 72 sn112=true := by
  have ks : children sn112=[sn113,sn114,sn115,sn116,sn117] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n113,n114,n115,n116,n117]

def sn110 : State := ⟨0,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n110 : Phys.check 8 73 sn110=true := by
  have ks : children sn110=[sn111,sn112] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n111,n112]

def sn119 : State := ⟨1,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n119 : Phys.check 8 72 sn119=true := by
  decide +kernel

def sn120 : State := ⟨3,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n120 : Phys.check 8 72 sn120=true := by
  decide +kernel

def sn118 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n118 : Phys.check 8 73 sn118=true := by
  have ks : children sn118=[sn119,sn120] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n119,n120]

def sn124 : State := ⟨0,6,7,4,[⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n124 : Phys.check 8 70 sn124=true := by
  decide +kernel

def sn126 : State := ⟨0,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n126 : Phys.check 8 69 sn126=true := by
  decide +kernel

def sn127 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n127 : Phys.check 8 69 sn127=true := by
  decide +kernel

def sn128 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,8⟩,⟨0,2,3,4⟩],5⟩
theorem n128 : Phys.check 8 69 sn128=true := by
  decide +kernel

def sn129 : State := ⟨2,8,8,3,[⟨1,3,0⟩,⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,8⟩,⟨0,2,3,4⟩],5⟩
theorem n129 : Phys.check 8 69 sn129=true := by
  decide +kernel

def sn125 : State := ⟨1,7,7,3,[⟨0,3,7⟩,⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n125 : Phys.check 8 70 sn125=true := by
  have ks : children sn125=[sn126,sn127,sn128,sn129] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n126,n127,n128,n129]

def sn123 : State := ⟨0,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n123 : Phys.check 8 71 sn123=true := by
  have ks : children sn123=[sn124,sn125] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n124,n125]

def sn130 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n130 : Phys.check 8 71 sn130=true := by
  decide +kernel

def sn131 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,7⟩,⟨0,2,3,4⟩],4⟩
theorem n131 : Phys.check 8 71 sn131=true := by
  decide +kernel

def sn132 : State := ⟨2,6,7,3,[⟨1,3,1⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,7⟩,⟨0,2,3,4⟩],4⟩
theorem n132 : Phys.check 8 71 sn132=true := by
  decide +kernel

def sn122 : State := ⟨1,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],4⟩
theorem n122 : Phys.check 8 72 sn122=true := by
  have ks : children sn122=[sn123,sn130,sn131,sn132] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n123,n130,n131,n132]

def sn134 : State := ⟨2,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n134 : Phys.check 8 71 sn134=true := by
  decide +kernel

def sn135 : State := ⟨4,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n135 : Phys.check 8 71 sn135=true := by
  decide +kernel

def sn140 : State := ⟨0,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n140 : Phys.check 8 67 sn140=true := by
  decide +kernel

def sn141 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n141 : Phys.check 8 67 sn141=true := by
  decide +kernel

def sn142 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,19⟩,⟨0,2,3,4⟩],5⟩
theorem n142 : Phys.check 8 67 sn142=true := by
  decide +kernel

def sn143 : State := ⟨2,10,19,3,[⟨1,3,9⟩,⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,19⟩,⟨0,2,3,4⟩],5⟩
theorem n143 : Phys.check 8 67 sn143=true := by
  decide +kernel

def sn139 : State := ⟨1,9,18,3,[⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n139 : Phys.check 8 68 sn139=true := by
  have ks : children sn139=[sn140,sn141,sn142,sn143] := rfl
  apply Phys.branchCertificate (f:=67) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n140,n141,n142,n143]

def sn144 : State := ⟨3,9,18,3,[⟨2,3,0⟩,⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n144 : Phys.check 8 68 sn144=true := by
  decide +kernel

def sn138 : State := ⟨2,8,16,3,[⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n138 : Phys.check 8 69 sn138=true := by
  have ks : children sn138=[sn139,sn144] := rfl
  apply Phys.branchCertificate (f:=68) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n139,n144]

def sn145 : State := ⟨4,8,16,3,[⟨3,3,(-8)⟩,⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n145 : Phys.check 8 69 sn145=true := by
  decide +kernel

def sn137 : State := ⟨3,7,13,3,[⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n137 : Phys.check 8 70 sn137=true := by
  have ks : children sn137=[sn138,sn145] := rfl
  apply Phys.branchCertificate (f:=69) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n138,n145]

def sn146 : State := ⟨5,7,13,3,[⟨4,3,(-15)⟩,⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],6⟩
theorem n146 : Phys.check 8 70 sn146=true := by
  decide +kernel

def sn136 : State := ⟨4,6,9,3,[⟨3,3,(-9)⟩,⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n136 : Phys.check 8 71 sn136=true := by
  have ks : children sn136=[sn137,sn146] := rfl
  apply Phys.branchCertificate (f:=70) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n137,n146]

def sn133 : State := ⟨3,5,6,3,[⟨2,3,(-4)⟩,⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],5⟩
theorem n133 : Phys.check 8 72 sn133=true := by
  have ks : children sn133=[sn134,sn135,sn136] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n134,n135,n136]

def sn121 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,4⟩],4⟩
theorem n121 : Phys.check 8 73 sn121=true := by
  have ks : children sn121=[sn122,sn133] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n122,n133]

def sn147 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,4⟩],4⟩
theorem n147 : Phys.check 8 73 sn147=true := by
  decide +kernel

def sn148 : State := ⟨2,4,4,3,[⟨1,3,0⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,4⟩],4⟩
theorem n148 : Phys.check 8 73 sn148=true := by
  decide +kernel

def sn109 : State := ⟨1,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n109 : Phys.check 8 74 sn109=true := by
  have ks : children sn109=[sn110,sn118,sn121,sn147,sn148] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n110,n118,n121,n147,n148]

def sn152 : State := ⟨0,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n152 : Phys.check 8 71 sn152=true := by
  decide +kernel

def sn153 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n153 : Phys.check 8 71 sn153=true := by
  decide +kernel

def sn154 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,2,3,9⟩],5⟩
theorem n154 : Phys.check 8 71 sn154=true := by
  decide +kernel

def sn155 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,3,9⟩],5⟩
theorem n155 : Phys.check 8 71 sn155=true := by
  decide +kernel

def sn156 : State := ⟨2,6,9,3,[⟨1,3,3⟩,⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,3,9⟩],5⟩
theorem n156 : Phys.check 8 71 sn156=true := by
  decide +kernel

def sn151 : State := ⟨1,5,8,3,[⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n151 : Phys.check 8 72 sn151=true := by
  have ks : children sn151=[sn152,sn153,sn154,sn155,sn156] := rfl
  apply Phys.branchCertificate (f:=71) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n152,n153,n154,n155,n156]

def sn157 : State := ⟨3,5,8,3,[⟨2,3,(-2)⟩,⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n157 : Phys.check 8 72 sn157=true := by
  decide +kernel

def sn150 : State := ⟨2,4,6,3,[⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n150 : Phys.check 8 73 sn150=true := by
  have ks : children sn150=[sn151,sn157] := rfl
  apply Phys.branchCertificate (f:=72) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n151,n157]

def sn158 : State := ⟨4,4,6,3,[⟨3,3,(-6)⟩,⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],6⟩
theorem n158 : Phys.check 8 73 sn158=true := by
  decide +kernel

def sn149 : State := ⟨3,3,3,3,[⟨2,3,(-3)⟩,⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],5⟩
theorem n149 : Phys.check 8 74 sn149=true := by
  have ks : children sn149=[sn150,sn158] := rfl
  apply Phys.branchCertificate (f:=73) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n150,n158]

def sn108 : State := ⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩
theorem n108 : Phys.check 8 75 sn108=true := by
  have ks : children sn108=[sn109,sn149] := rfl
  apply Phys.branchCertificate (f:=74) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n109,n149]

end RecamanExcursionBand.Cert8

theorem recaman_eight_height_band_certificate_group_01 :
    RecamanExcursionBand.Phys.check 8 76 (⟨0,0,0,4,[⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 75 (⟨0,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩ : RecamanExcursionBand.State) = true ∧
    RecamanExcursionBand.Phys.check 8 75 (⟨2,2,1,3,[⟨1,3,(-1)⟩,⟨0,3,0⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],4⟩ : RecamanExcursionBand.State) = true := by
  exact ⟨RecamanExcursionBand.Cert8.n4,RecamanExcursionBand.Cert8.n58,RecamanExcursionBand.Cert8.n108⟩
