import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanHeightBandCertificateImpliesCapacity
import AFTD.Kb.Tcs.RecamanFiveHeightBandCapacity

/-!
# recaman_six_height_band_capacity

Topic: combinatorics   Node: 1b4d2c840c97

Provenance: helper lemma. OP-2872, arXiv:2612.03291 §7. AFTD height-band route to the witness–descent problem.

In any finite integer sign walk and any translate of 6 consecutive departure heights, the witnessed rises on those levels are at most the descents on those levels and their two immediate neighboring levels.
-/

namespace RecamanExcursionBand.Cert6
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn3 : State := ⟨0,0,0,3,[⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n3 : Phys.check 6 39 sn3=true := by
  decide +kernel

def sn5 : State := ⟨0,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n5 : Phys.check 6 38 sn5=true := by
  decide +kernel

def sn6 : State := ⟨2,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n6 : Phys.check 6 38 sn6=true := by
  decide +kernel

def sn8 : State := ⟨1,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],2⟩
theorem n8 : Phys.check 6 37 sn8=true := by
  decide +kernel

def sn9 : State := ⟨3,3,3,2,[⟨2,2,(-3)⟩,⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],3⟩
theorem n9 : Phys.check 6 37 sn9=true := by
  decide +kernel

def sn7 : State := ⟨2,2,1,2,[⟨1,2,(-1)⟩,⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,1,2,1⟩],2⟩
theorem n7 : Phys.check 6 38 sn7=true := by
  have ks : children sn7=[sn8,sn9] := rfl
  apply Phys.branchCertificate (f:=37) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n8,n9]

def sn4 : State := ⟨1,1,0,2,[⟨0,2,0⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n4 : Phys.check 6 39 sn4=true := by
  have ks : children sn4=[sn5,sn6,sn7] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n5,n6,n7]

def sn2 : State := ⟨0,0,0,2,[⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n2 : Phys.check 6 40 sn2=true := by
  have ks : children sn2=[sn3,sn4] := rfl
  apply Phys.branchCertificate (f:=39) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n3,n4]

def sn12 : State := ⟨0,2,1,2,[⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n12 : Phys.check 6 38 sn12=true := by
  decide +kernel

def sn13 : State := ⟨1,3,1,1,[⟨0,1,1⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n13 : Phys.check 6 38 sn13=true := by
  decide +kernel

def sn11 : State := ⟨0,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n11 : Phys.check 6 39 sn11=true := by
  have ks : children sn11=[sn12,sn13] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n12,n13]

def sn16 : State := ⟨0,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n16 : Phys.check 6 37 sn16=true := by
  decide +kernel

def sn17 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n17 : Phys.check 6 37 sn17=true := by
  decide +kernel

def sn18 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,4⟩],2⟩
theorem n18 : Phys.check 6 37 sn18=true := by
  decide +kernel

def sn15 : State := ⟨1,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n15 : Phys.check 6 38 sn15=true := by
  have ks : children sn15=[sn16,sn17,sn18] := rfl
  apply Phys.branchCertificate (f:=37) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n16,n17,n18]

def sn19 : State := ⟨3,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],3⟩
theorem n19 : Phys.check 6 38 sn19=true := by
  decide +kernel

def sn14 : State := ⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[],2⟩
theorem n14 : Phys.check 6 39 sn14=true := by
  have ks : children sn14=[sn15,sn19] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n15,n19]

def sn23 : State := ⟨0,4,4,2,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],3⟩
theorem n23 : Phys.check 6 36 sn23=true := by
  decide +kernel

def sn24 : State := ⟨1,5,4,1,[⟨0,1,4⟩,⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n24 : Phys.check 6 36 sn24=true := by
  decide +kernel

def sn22 : State := ⟨0,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n22 : Phys.check 6 37 sn22=true := by
  have ks : children sn22=[sn23,sn24] := rfl
  apply Phys.branchCertificate (f:=36) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n23,n24]

def sn25 : State := ⟨2,4,4,1,[⟨1,1,0⟩,⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n25 : Phys.check 6 37 sn25=true := by
  decide +kernel

def sn21 : State := ⟨1,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],1⟩
theorem n21 : Phys.check 6 38 sn21=true := by
  have ks : children sn21=[sn22,sn25] := rfl
  apply Phys.branchCertificate (f:=37) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n22,n25]

def sn26 : State := ⟨3,3,3,1,[⟨2,1,(-3)⟩,⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n26 : Phys.check 6 38 sn26=true := by
  decide +kernel

def sn20 : State := ⟨2,2,1,1,[⟨1,1,(-1)⟩,⟨0,1,0⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],1⟩
theorem n20 : Phys.check 6 39 sn20=true := by
  have ks : children sn20=[sn21,sn26] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n21,n26]

def sn10 : State := ⟨1,1,0,1,[⟨0,1,0⟩,⟨0,0,0⟩],[],1⟩
theorem n10 : Phys.check 6 40 sn10=true := by
  have ks : children sn10=[sn11,sn14,sn20] := rfl
  apply Phys.branchCertificate (f:=39) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n11,n14,n20]

end RecamanExcursionBand.Cert6

namespace RecamanExcursionBand.Cert6
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def sn1 : State := ⟨0,0,0,1,[⟨0,0,0⟩],[],1⟩
theorem n1 : Phys.check 6 41 sn1=true := by
  have ks : children sn1=[sn2,sn10] := rfl
  apply Phys.branchCertificate (f:=40) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n2,n10]

def sn30 : State := ⟨0,2,1,2,[⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n30 : Phys.check 6 38 sn30=true := by
  decide +kernel

def sn32 : State := ⟨0,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n32 : Phys.check 6 37 sn32=true := by
  decide +kernel

def sn33 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n33 : Phys.check 6 37 sn33=true := by
  decide +kernel

def sn34 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,1⟩],2⟩
theorem n34 : Phys.check 6 37 sn34=true := by
  decide +kernel

def sn35 : State := ⟨2,4,2,1,[⟨1,1,(-2)⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[⟨0,0,1,2⟩],2⟩
theorem n35 : Phys.check 6 37 sn35=true := by
  decide +kernel

def sn31 : State := ⟨1,3,1,1,[⟨0,1,1⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n31 : Phys.check 6 38 sn31=true := by
  have ks : children sn31=[sn32,sn33,sn34,sn35] := rfl
  apply Phys.branchCertificate (f:=37) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n32,n33,n34,n35]

def sn29 : State := ⟨0,2,1,1,[⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n29 : Phys.check 6 39 sn29=true := by
  have ks : children sn29=[sn30,sn31] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n30,n31]

def sn37 : State := ⟨0,4,2,0,[⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n37 : Phys.check 6 38 sn37=true := by
  decide +kernel

def sn39 : State := ⟨1,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n39 : Phys.check 6 37 sn39=true := by
  decide +kernel

def sn40 : State := ⟨3,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],3⟩
theorem n40 : Phys.check 6 37 sn40=true := by
  decide +kernel

def sn41 : State := ⟨3,5,4,0,[⟨2,0,(-6)⟩,⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n41 : Phys.check 6 37 sn41=true := by
  decide +kernel

def sn38 : State := ⟨2,4,2,0,[⟨1,0,(-2)⟩,⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n38 : Phys.check 6 38 sn38=true := by
  have ks : children sn38=[sn39,sn40,sn41] := rfl
  apply Phys.branchCertificate (f:=37) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n39,n40,n41]

def sn36 : State := ⟨1,3,1,0,[⟨0,0,1⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n36 : Phys.check 6 39 sn36=true := by
  have ks : children sn36=[sn37,sn38] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n37,n38]

def sn28 : State := ⟨0,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n28 : Phys.check 6 40 sn28=true := by
  have ks : children sn28=[sn29,sn36] := rfl
  apply Phys.branchCertificate (f:=39) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n29,n36]

def sn44 : State := ⟨0,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n44 : Phys.check 6 38 sn44=true := by
  decide +kernel

def sn45 : State := ⟨2,4,4,0,[⟨1,0,0⟩,⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n45 : Phys.check 6 38 sn45=true := by
  decide +kernel

def sn43 : State := ⟨1,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n43 : Phys.check 6 39 sn43=true := by
  have ks : children sn43=[sn44,sn45] := rfl
  apply Phys.branchCertificate (f:=38) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n44,n45]

def sn46 : State := ⟨3,3,3,0,[⟨2,0,(-3)⟩,⟨1,0,(-1)⟩,⟨0,0,0⟩],[],2⟩
theorem n46 : Phys.check 6 39 sn46=true := by
  decide +kernel

def sn42 : State := ⟨2,2,1,0,[⟨1,0,(-1)⟩,⟨0,0,0⟩],[],1⟩
theorem n42 : Phys.check 6 40 sn42=true := by
  have ks : children sn42=[sn43,sn46] := rfl
  apply Phys.branchCertificate (f:=39) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n43,n46]

def sn27 : State := ⟨1,1,0,0,[⟨0,0,0⟩],[],0⟩
theorem n27 : Phys.check 6 41 sn27=true := by
  have ks : children sn27=[sn28,sn42] := rfl
  apply Phys.branchCertificate (f:=40) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n28,n42]

def sn0 : State := ⟨0,0,0,0,[],[],0⟩
theorem n0 : Phys.check 6 42 sn0=true := by
  have ks : children sn0=[sn1,sn27] := rfl
  apply Phys.branchCertificate (f:=41) (by decide +kernel) (by decide +kernel)
  rw [ks]
  simp only [List.all_cons,List.all_nil,Bool.true_and,n1,n27]

end RecamanExcursionBand.Cert6

namespace RecamanExcursionBand.Phys
theorem rootsThrough6 (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 6) : Safe j {} := by
  by_cases low : j ≤ 5
  · exact rootsThrough5 j lo low
  · have eq : j=6 := by omega
    subst j
    exact ⟨_,RecamanExcursionBand.Cert6.n0⟩
end RecamanExcursionBand.Phys

theorem recaman_six_height_band_capacity (N : Nat) (u : Fin (N+1) → Int) (hu : finite_walk N u) (b : Int) :
    ((finite_walk_witnessed_up_steps u).filter (fun t => b+1 ≤ u t.castSucc ∧ u t.castSucc ≤ b+6)).card ≤
    ((finite_walk_down_steps u).filter (fun t => b ≤ u t.castSucc ∧ u t.castSucc ≤ b+7)).card := by
  simpa only [show ((6:Nat):Int) = (6:Int) from rfl, show b+(6:Int)+1=b+7 by omega] using
    (recaman_height_band_certificate_implies_capacity 6 (by decide) RecamanExcursionBand.Phys.rootsThrough6 N u hu b)
