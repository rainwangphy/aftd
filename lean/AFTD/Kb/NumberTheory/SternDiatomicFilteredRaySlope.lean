import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSixteenMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredGrowingMultiplier
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerLowerSlope

/-!
# stern_diatomic_filtered_ray_slope

Topic: elementary_number_theory   Node: e7ee3f60b3a3

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For every natural number m set M=1024. Use the function sternDiatomic from the knowledge base. For j in ℕ compute the natural number (sternDiatomic j + sternDiatomic (j+1) + sternDiatomic (j+2)) / 2 by floor division in ℕ. Then cast this natural number to the ring ZMod M and call it b(j). For h,k in ℕ let H(h,k) be the determinant in that ring of the matrix with entries b(i+j+h) for i,j in Fin k using natural indices. For k in ℕ define R(k) = H(4,k−2) * Ring.inverse(H(0,k)), a product in ZMod 1024 with k−2 taken in ℕ. Set n=512*(m+1). If the ring element 64 divides R(n) in ZMod 1024 then R(4*n)−R(n)=512 in this ring.
-/

namespace DiatomicRayStep
open DiatomicRatioScale DiatomicBatch
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 4500
local notation "R" => ZMod 1024
lemma divide4 (c : R) (h : (64:R) ∣ 4*c) : (16:R) ∣ c := by
  obtain ⟨z,hz⟩:=h
  let t:=c-16*z
  have a : (4:R)*t=0:=by unfold t;linear_combination hz
  have b : ((↑(4*t.val):R))=0 := by push_cast;rw [ZMod.natCast_zmod_val,a]
  have f : 1024 ∣ 4*t.val:=(CharP.cast_eq_zero_iff (ZMod 1024) 1024 _).mp b
  have e:=(Nat.cast_dvd_cast (α:=R) (show 16∣t.val by omega))
  rw [Nat.cast_ofNat,ZMod.natCast_zmod_val] at e
  simpa only [t,sub_add_cancel] using dvd_add e (dvd_mul_right 16 z)
lemma factor16 (a b c : R) (ha : (8:R) ∣ a-4) (hb : (8:R) ∣ b)
    (h : (64:R) ∣ a*c-b^2) : (16:R) ∣ c := by
  obtain ⟨r,hr⟩:=ha
  obtain ⟨s,rfl⟩:=hb
  obtain ⟨t,ht⟩:=h
  apply divide4
  rw [sub_eq_iff_eq_add] at hr
  rw [hr] at ht
  refine ⟨(1-2*r+4*r^2-8*r^3)*(t+s^2)+r^4*c,?_⟩
  linear_combination (1-2*r+4*r^2-8*r^3)*ht
lemma prod2 (t : R) : (2:R) ∣ t*(t-1) := by
  obtain ⟨q,hq⟩:=Int.even_mul_pred_self t.val
  have u:=congrArg (fun a : ℤ=>(a:R)) hq
  push_cast at u
  rw [ZMod.natCast_zmod_val,←two_mul] at u
  exact ⟨_,u⟩
lemma from16 (a b c u v w : R) (ha : (8:R) ∣ a-4) (hb : (8:R) ∣ b)
    (hu : (64:R) ∣ u-a+2*c-32) (hv : (64:R) ∣ v-b-4*c)
    (hw : (256:R) ∣ w-c-128) (hc : (16:R) ∣ c) :
    (u*w-v^2)-(a*c-b^2)=512 := by
  obtain ⟨t,rfl⟩:=hc
  obtain ⟨r,hr⟩:=ha
  obtain ⟨s,rfl⟩:=hb
  obtain ⟨x,hx⟩:=hu
  obtain ⟨y,hy⟩:=hv
  obtain ⟨z,hz⟩:=hw
  obtain ⟨q,hq⟩:=prod2 t
  have h1 : u=a+32-32*t+64*x := by linear_combination hx
  have h2 : v=8*s+64*(t+y) := by linear_combination hy
  have h3 : w=16*t+128+256*z := by linear_combination hz
  rw [h1,h2,h3,sub_eq_iff_eq_add.mp hr]
  have H : (1024:R)=0:=by decide
  let U:=r+4-4*t+8*x
  linear_combination -512*hq+(U+(1+2*U)*z-q+x*t-s*(t+y)-4*(t+y)^2)*H
end
end DiatomicRayStep
namespace DiatomicRayStep
open DiatomicRatioScale DiatomicBatch DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
local notation "R" => ZMod 1024
lemma projectC (p m a : ℕ) (h : p≤9) (i j : Fin 2) :
    cut 9 p h (corner 9 m a i j) = corner p m a i j :=
  reduceVal m i j 0 a 9 p h
lemma four8 (m a : ℕ) : (8:R) ∣ corner 9 m a 0 0-4 := by
  have t : (2:A 7)^3 ∣ corner 7 m a 0 0-4 := by
    let k:=2^a*(m+1)-1
    have hk : k+1=2^a*(m+1):=Nat.sub_add_cancel (show 0<2^a*(m+1) by positivity)
    obtain ⟨d,_⟩ : ∃ d : DiatomicRay.Frame (order m (a+1)), DiatomicCube.Aligned d := by
      rw [show order m (a+1)=8*k+8 by
        unfold order;rw [pow_succ,show 8*k+8=8*(k+1) by ring,hk];ring]
      exact DiatomicCube.alignedFrame k
    have e:=DiatomicCube.Jet.bridge (d:=d) d.r d.r [] [] rfl rfl
    have eq : moment 7 m (a+1) ([]++[].reverse) = corner 7 m a 0 0 := by
      let j:=zeroI m (a+1)
      have q : unitV 7 j=Pi.single j 1 := by funext t;simp [unitV,Pi.single_apply]
      change solve (unitV 7 j) j=(K 7 (order m (a+1)))⁻¹ j j
      simp [solve,q]
    rw [eq] at e
    have unit : IsUnit (d.L:ZMod 256) := by
      simpa using (DiatomicCube.Scheme.unit9 d.odd).map
        (ZMod.castHom (by decide : 256 ∣ 512) (ZMod 256))
    obtain ⟨u,hu⟩:=d.vals.1
    have ho:=d.odd
    obtain ⟨y,hy⟩:=(show (2:ℤ) ∣ d.L-1 by omega)
    rw [sub_eq_iff_eq_add] at hy
    have f:=congrArg (fun x : ℤ=>(x:ZMod 256)) hu
    push_cast at f
    change (8:ZMod 256) ∣ corner 7 m a 0 0-4
    apply (unit.pow 2).dvd_mul_left.mp
    rw [mul_sub,←e,hy]
    push_cast
    refine ⟨(u:ZMod 256)-2*(y:ZMod 256)^2-2*y,?_⟩
    linear_combination f
  change (2:A 9)^3 ∣ _
  apply recover (cut 9 7 (by decide)) (by decide)
  rwa [map_sub,projectC,map_ofNat]
lemma eightB (m a : ℕ) (ha : 3≤a) : (8:R) ∣ corner 9 m a 0 1 := by
  change (2:A 9)^3 ∣ _
  apply recover (cut 9 4 (by decide)) (by decide)
  rw [projectC]
  exact (lows m a ha).2.1.1
lemma slope (m a : ℕ) (ha : 6≤a)
    (h : (64:R) ∣ ray m a 9) : ray m (a+2) 9-ray m a 9=512 := by
  have h3 : 3≤a:=by omega
  obtain ⟨d0,d1⟩:=stern_diatomic_inverse_corner_first_row m a h3
  have d2:=stern_diatomic_inverse_corner_lower_slope m a ha
  simp only [topMinor,piece] at h ⊢
  apply from16 _ _ _ _ _ _ (four8 m a) (eightB m a h3) _ _ _
    (factor16 _ _ _ (four8 m a) (eightB m a h3) h)
  · change (2:A 9)^6 ∣ _
    apply recover (cut 9 5 (by decide)) (by decide)
    simp only [map_sub,map_add,map_mul,projectC,map_ofNat,d0,sub_self,dvd_zero]
  · change (2:A 9)^6 ∣ _
    apply recover (cut 9 5 (by decide)) (by decide)
    simp only [map_sub,map_mul,projectC,map_ofNat,d1,sub_self,dvd_zero]
  · change (2:A 9)^8 ∣ _
    apply recover (cut 9 7 (by decide)) (by decide)
    simp only [map_sub,projectC,map_ofNat,d2,sub_self,dvd_zero]
end
end DiatomicRayStep

theorem stern_diatomic_filtered_ray_slope (m : ℕ) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod 1024)
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun n : ℕ => H 4 (n-2)*Ring.inverse (H 0 n)
    let n:=512*(m+1)
    (64:ZMod 1024) ∣ R n → R (4*n)-R n=512 := by
  intro b H R n
  have e : n = DiatomicBatch.order m (6+1):=by unfold n DiatomicBatch.order;norm_num;ring
  have f : 4*n=DiatomicBatch.order m (6+2+1):=by unfold n DiatomicBatch.order;norm_num
  rw [f,e]
  exact DiatomicRayStep.slope m 6 (by decide)
