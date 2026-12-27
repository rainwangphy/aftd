import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerCurvature
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRowCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRaySlope
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerSlope

/-!
# stern_diatomic_filtered_ray_curvature

Topic: elementary_number_theory   Node: aaa81843cdb4

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For a positive multiple n=2048(m+1), let b be the floor of half the sum of three consecutive diatomic values and H(h,n) its Hankel determinant at shift h and order n modulo 2048. Write R(n)=H(4,n−2) times the ring inverse of H(0,n). Then the second difference R(16n)−2R(4n)+R(n) equals 32R(n) modulo 2048.
-/

namespace DiatomicCurve
open DiatomicRatioScale DiatomicBatch
noncomputable section
local notation "R" => ZMod 2048
set_option maxHeartbeats 2200000
set_option maxRecDepth 4400

lemma zprod {a b x y : R} (h : a ∣ x) (g : b ∣ y) (d : a*b=0) : x*y=0 := by
  obtain ⟨s,rfl⟩:=h
  obtain ⟨t,rfl⟩:=g
  rw [mul_mul_mul_comm,d,zero_mul]
lemma even2 (x : R) : (2:R) ∣ x*(x-1) := by
  obtain ⟨q,hq⟩:=Int.even_mul_pred_self x.val
  have u:=congrArg (fun a : ℤ=>(a:R)) hq
  push_cast at u
  rw [ZMod.natCast_zmod_val,←two_mul] at u
  exact ⟨_,u⟩
lemma lowTerm (a b c : R) (ha : (8:R) ∣ a-4) (hb : (8:R) ∣ b) (hc : (8:R) ∣ c) :
    16*c*c=32*(a*c-b^2) := by
  obtain ⟨x,hx⟩:=ha
  rw [sub_eq_iff_eq_add.mp hx]
  obtain ⟨y,rfl⟩:=hb
  obtain ⟨z,rfl⟩:=hc
  obtain ⟨u,hu⟩:=even2 z
  have w : (2048:R)=0:=by decide
  linear_combination 1024*hu+(u-x*z+y^2)*w

lemma pass (a b c u v w x y z : R)
    (ha : (8:R) ∣ a-4) (hb : (8:R) ∣ b) (hc : (8:R) ∣ c)
    (hu : (64:R) ∣ u-a+2*c-32) (hv : (64:R) ∣ v-b-4*c)
    (hw : (256:R) ∣ w-c-128)
    (hx : (256:R) ∣ (x-u)-(u-a)-16*c)
    (hy : (256:R) ∣ (y-v)-(v-b))
    (hz : (512:R) ∣ (z-w)-(w-c)) :
    ((x*z-y^2)-(u*w-v^2))-((u*w-v^2)-(a*c-b^2))=32*(a*c-b^2) := by
  have hX : (16:R) ∣ u-a := by
    obtain ⟨i,h⟩:=hu
    obtain ⟨j,e⟩:=hc
    exact ⟨4*i-j+2,by linear_combination h-2*e⟩
  have hY : (32:R) ∣ v-b := by
    obtain ⟨i,h⟩:=hv
    obtain ⟨j,e⟩:=hc
    exact ⟨2*i+j,by linear_combination h+4*e⟩
  have hZ : (128:R) ∣ w-c := by
    obtain ⟨i,h⟩:=hw
    exact ⟨2*i+1,by linear_combination h⟩
  have hU : (128:R) ∣ (x-u)-(u-a) := by
    obtain ⟨i,h⟩:=hx
    obtain ⟨j,e⟩:=hc
    exact ⟨2*i+j,by linear_combination h+16*e⟩
  have h4 : (4:R) ∣ x := by
    obtain ⟨i,h⟩:=ha
    obtain ⟨j,e⟩:=hX
    obtain ⟨k,f⟩:=hU
    exact ⟨2*i+1+8*j+32*k,by linear_combination h+2*e+f⟩
  have h8 : (8:R) ∣ y+b+2*(v-b) := by
    obtain ⟨i,h⟩:=hb
    obtain ⟨j,e⟩:=hY
    obtain ⟨k,f⟩:=hy
    exact ⟨2*i+16*j+32*k,by linear_combination 2*h+4*e+f⟩
  have g1:=zprod h4 hz (by decide)
  have g2:=zprod h8 hy (by decide)
  have g3:=zprod hX hZ (by decide)
  have g4:=zprod hU hZ (by decide)
  have g5:=zprod hx hc (by decide)
  have g6 : 2*(v-b)^2=0 := by
    obtain ⟨j,h⟩:=hY
    rw [h,mul_pow,←mul_assoc,show (2:R)*32^2=0 by decide,zero_mul]
  linear_combination g1-g2+2*g3+2*g4+g5-g6+lowTerm a b c ha hb hc

lemma pc (p m a : ℕ) (h : p≤10) (i j : Fin 2) :
    cut 10 p h (corner 10 m a i j)=corner p m a i j := reduceVal m i j 0 a 10 p h
lemma curved (m a : ℕ) (ha : 8≤a) :
    (ray m (a+4) 10-ray m (a+2) 10)-(ray m (a+2) 10-ray m a 10)=32*ray m a 10 := by
  have h3 : 3≤a:=by omega
  obtain ⟨d0,d1⟩:=stern_diatomic_inverse_corner_first_row m a h3
  have d2:=stern_diatomic_inverse_corner_lower_slope m a (by omega)
  obtain ⟨d3,d4⟩:=stern_diatomic_inverse_corner_first_row_curvature m a ha
  have d5:=stern_diatomic_inverse_corner_lower_curvature m a ha
  simp only [topMinor,piece]
  apply pass
  · change (2:A 10)^3 ∣ _
    apply recover (cut 10 9 (by decide)) (by decide)
    rw [map_sub,pc,map_ofNat]
    exact DiatomicRayStep.four8 m a
  · change (2:A 10)^3 ∣ _
    apply recover (cut 10 9 (by decide)) (by decide)
    rw [pc]
    exact DiatomicRayStep.eightB m a h3
  · change (2:A 10)^3 ∣ _
    apply recover (cut 10 4 (by decide)) (by decide)
    rw [pc]
    exact (lows m a h3).2.2.1
  · change (2:A 10)^6 ∣ _
    apply recover (cut 10 5 (by decide)) (by decide)
    simp only [map_sub,map_add,map_mul,pc,map_ofNat,d0,sub_self,dvd_zero]
  · change (2:A 10)^6 ∣ _
    apply recover (cut 10 5 (by decide)) (by decide)
    simp only [map_sub,map_mul,pc,map_ofNat,d1,sub_self,dvd_zero]
  · change (2:A 10)^8 ∣ _
    apply recover (cut 10 7 (by decide)) (by decide)
    simp only [map_sub,pc,map_ofNat,d2,sub_self,dvd_zero]
  · change (2:A 10)^8 ∣ _
    apply recover (cut 10 8 (by decide)) (by decide)
    simp only [map_sub,map_mul,pc,map_ofNat]
    exact d3
  · change (2:A 10)^8 ∣ _
    apply recover (cut 10 8 (by decide)) (by decide)
    simp only [map_sub,pc]
    exact d4
  · change (2:A 10)^9 ∣ _
    apply recover (cut 10 8 (by decide)) (by decide)
    simp only [map_sub,pc]
    rw [d5]
    exact dvd_zero _
end
end DiatomicCurve

theorem stern_diatomic_filtered_ray_curvature (m : ℕ) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod 2048)
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun n : ℕ => H 4 (n-2)*Ring.inverse (H 0 n)
    let n:=2048*(m+1)
    (R (16*n)-R (4*n))-(R (4*n)-R n)=32*R n := by
  intro b H R n
  have x : n=DiatomicBatch.order m (8+1):=by unfold n DiatomicBatch.order;norm_num <;> ring
  have y : 4*n=DiatomicBatch.order m (8+2+1):=by unfold n DiatomicBatch.order;norm_num <;> ring
  have z : 16*n=DiatomicBatch.order m (8+4+1):=by unfold n DiatomicBatch.order;norm_num <;> ring
  rw [z,y,x]
  exact DiatomicCurve.curved m 8 (by decide)
