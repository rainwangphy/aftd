import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondDifference
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedFilterModEight
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_filtered_sixteen_multiplier

Topic: elementary_number_theory   Node: 58bea7f65583

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For natural m and k set n=64(m+1). Let b(j) be the natural floor of half the sum of the three consecutive diatomic values starting at j, then cast to integers modulo 512. Write H(h,t) for the order t determinant on b(i+j+h) with zero-based indices, and R(t)=H(4,t−2) times Ring.inverse of H(0,t). Then R(16^k n) equals 9^k times R(n) modulo 512.
-/

namespace DiatomicCube.Scheme
open DiatomicRay
open DiatomicRep Matrix LUMoment
noncomputable section
set_option maxHeartbeats 1400000

lemma starter (m : ℕ) :
    let n:=32*(m+1)
    (32:ℤ) ∣ gap (n-2) ∧ (256:ℤ) ∣ gap (4*n-2)-5*gap (n-2) := by
  intro n
  have x : (128:ℤ) ∣ gap (2*n-2)-3*gap (n-2) := by
    rw [show 2*n-2=32*(2*m+1)+30 by unfold n;omega, show n-2=16*(2*m+1)+14 by unfold n;omega]
    exact stern_diatomic_filtered_redoubling _
  have y : (128:ℤ) ∣ gap (4*n-2)-3*gap (2*n-2) := by
    rw [show 4*n-2=32*(4*m+3)+30 by unfold n;omega,show 2*n-2=16*(4*m+3)+14 by unfold n;omega]
    exact stern_diatomic_filtered_redoubling _
  have z : (256:ℤ) ∣ gap (4*n-2)-2*gap (2*n-2)+gap (n-2) := by
    rw [show 4*n-2=128*m+126 by unfold n;omega,show 2*n-2=64*m+62 by unfold n;omega,
      show n-2=32*m+30 by unfold n;omega]
    exact conclude m
  omega

lemma crossStarter (m : ℕ) :
    let n:=32*(m+1)
    (256:ℤ) ∣ gap (4*n-2)*(full n).det-5*gap (n-2)*(full (4*n)).det := by
  intro n
  obtain ⟨a,b⟩:=starter m
  have h1 : (8:ℤ) ∣ (full n).det-5 := by
    rw [show n=16*(2*m+1)+16 by unfold n;omega]
    exact DiatomicEight.end8 _
  have h2 : (8:ℤ) ∣ (full (4*n)).det-5 := by
    rw [show 4*n=16*(8*m+7)+16 by unfold n;omega]
    exact DiatomicEight.end8 _
  rw [show gap (4*n-2)*(full n).det-5*gap (n-2)*(full (4*n)).det =
      (gap (4*n-2)-5*gap (n-2))*(full n).det+5*gap (n-2)*((full n).det-(full (4*n)).det) by ring]
  exact dvd_add (dvd_mul_of_dvd_left b _) (mul_dvd_mul (dvd_mul_of_dvd_right a _) (show (8:ℤ) ∣
    (full n).det-(full (4*n)).det by omega))

lemma stepNine (m : ℕ) :
    let n:=64*(m+1)
    normGap (16*n)=9*normGap n := by
  intro n
  have h : (256:ℤ) ∣ gap (4*n-2)*(full n).det-5*gap (n-2)*(full (4*n)).det := by
    rw [show n=32*(2*m+1+1) by unfold n;omega]
    exact crossStarter _
  have e : (512:ℤ) ∣ 2*(gap (4*n-2)*(full n).det-5*gap (n-2)*(full (4*n)).det) :=
    mul_dvd_mul (dvd_refl (2:ℤ)) h
  have a := (CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr e
  simp only [Int.cast_mul,Int.cast_sub,Int.cast_ofNat] at a
  have u := unit9 (oddD (n:=n) (by unfold n;omega))
  have v := unit9 (oddD (n:=4*n) (by unfold n;omega))
  have b : 2*(normGap (4*n)-5*normGap n)=0 := by
    have f := Ring.inverse_mul_cancel _ u
    have g := Ring.inverse_mul_cancel _ v
    unfold normGap
    linear_combination Ring.inverse ((full n).det:ZMod 512) * Ring.inverse ((full (4*n)).det:ZMod 512) * a -
      2 * (gap (4*n-2):ZMod 512) * Ring.inverse ((full (4*n)).det:ZMod 512) * f +
      10 * (gap (n-2):ZMod 512) * Ring.inverse ((full n).det:ZMod 512) * g
  have c : normGap (16*n)-2*normGap (4*n)+normGap n=0 := doneNine m
  linear_combination c+b

end
end DiatomicCube.Scheme

theorem stern_diatomic_filtered_sixteen_multiplier (m k : ℕ) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod 512)
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun n : ℕ => H 4 (n-2)*Ring.inverse (H 0 n)
    let n:=64*(m+1)
    R (16^k*n) = 9^k * R n := by
  intro b H R n
  have one (t : ℕ) (ht : 0<t) : R (16*(64*t))=9*R (64*t) := by
    obtain ⟨s,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    have h (u : ℕ) : R u=DiatomicCube.Scheme.normGap u:=DiatomicCube.Scheme.interpret u
    rw [h,h]
    exact DiatomicCube.Scheme.stepNine _
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mul,one_mul]
  | succ k ih =>
    have v:=one (16^k*(m+1)) (by positivity)
    rw [show 64*(16^k*(m+1))=16^k*n by unfold n;ring] at v
    rw [pow_succ',mul_assoc,v,ih,pow_succ',mul_assoc]
