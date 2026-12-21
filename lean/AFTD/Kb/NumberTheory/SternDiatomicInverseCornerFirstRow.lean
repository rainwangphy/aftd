import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondDifference
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredMixedDifferences
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_inverse_corner_first_row

Topic: elementary_number_theory   Node: 02355abdfaae

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

At exponent u and natural m, write C(u) for the leading two by two inverse corner of the unshifted Hankel matrix of order 8(m+1) times 2^u on the floor of half the sum of three consecutive diatomic values, taken modulo 64. This is DiatomicBatch.corner 5 m u. For every natural a at least three the zero-based first row of C(a+2) minus C(a) is (32−2C(a)₁₁, 4C(a)₁₁).
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Lift
variable {d : Frame n} (l : Lift d)
def waveX := l.p-aa d • d.f 2
def waveY := l.q-l.w
def zeroRow (z : Z n) := X₀ l.waveX z + X₀ l.waveY z + Y₀ l.waveY z
def oneRow (z : Z n) := Y₀ l.waveX z-X₀ l.waveY z+2*K₀ l.waveY z

lemma waveRows :
    (4:ℤ) ∣ l.oneRow l.p-l.zeroRow l.waveY ∧
    (4:ℤ) ∣ l.zeroRow (d.f 1) ∧ (4:ℤ) ∣ l.zeroRow (d.f 2) := by
  obtain ⟨a,ha⟩:=l.init.1
  obtain ⟨g,hg⟩:=l.init.2
  have t (z : Z n) :
      (4:ℤ) ∣ l.zeroRow z-2*((g-a)*ev s z 0+a*ev s z 1) :=
    testRow _ _ z l.periodic a g ha hg 0 (by decide)
  have u : (4:ℤ) ∣ l.oneRow l.p-2*((g-a)*ev s l.p 1+a*ev s l.p 2) := by
    have e:=testRow _ _ l.p l.periodic a g ha hg 1 le_rfl
    have r : X₀ l.waveY l.p+Y₀ l.waveY l.p+form (DiatomicRep.A 2) l.waveY l.p=2*K₀ l.waveY l.p := by
      unfold DiatomicRep.A DiatomicRep.B
      rw [eval,eval,eval,eval,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [←add_mul,←add_mul,Nat.add_zero,ev2,mul_assoc]
    unfold oneRow waveX waveY at *
    norm_num only [Nat.reduceAdd] at e
    omega
  have v (i : ℕ) (hi : i≤3) : (4:ℤ) ∣ l.zeroRow (d.f i) := by
    have j (k : ℕ) (hk : k<n) : (2:ℤ) ∣ ev s (d.f i) k := by
      have y:=d.sx i hi (Pi.single (⟨k,hk⟩ : Fin n) 1)
      unfold DiatomicRep.A at y
      rw [atUnit,Nat.add_zero] at y
      exact y
    have e:=d.hn4
    have f:=d.hn
    have o:=(dvd_mul_of_dvd_right (j 0 (by omega)) (g-a))
    have p:=(dvd_mul_of_dvd_right (j 1 (by omega)) a)
    have h:=mul_dvd_mul (dvd_refl (2:ℤ)) (dvd_add o p)
    have z:=t (d.f i)
    omega
  refine ⟨?_,v 1 (by decide),v 2 (by decide)⟩
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  obtain ⟨w0,w1⟩:=l.wt
  have c:=ev2 l.p 0
  have b : (2:ℤ) ∣ ev s l.p 1-ev s l.waveY 0 := by
    unfold waveY
    rw [en]
    cases z:d.α <;> simp only [aa,bb,z,if_true,if_false,Bool.false_eq_true] at * <;> omega
  have e : (2:ℤ) ∣ ev s l.p 2-ev s l.waveY 1 := by
    unfold waveY
    rw [en]
    norm_num only [Nat.reduceAdd] at c
    omega
  have h:=mul_dvd_mul (dvd_refl (2:ℤ)) (dvd_add (dvd_mul_of_dvd_right b (g-a))
    (dvd_mul_of_dvd_right e a))
  have f:=t l.waveY
  simp only [mul_sub] at h
  omega

lemma parMix :
    (2:ℤ) ∣ X₀ l.w l.p-bb d ∧ (2:ℤ) ∣ X₀ l.p l.q-1 ∧
    (2:ℤ) ∣ X₀ l.w l.q-bb d ∧ (2:ℤ) ∣ Y₀ l.w l.q-1 := by
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  obtain ⟨w0,w1⟩:=l.wt
  have a:=formPer l.w l.p _ _ w0 w1
  have b:=formPer l.p l.q _ _ p0 p1
  have c:=formPer l.w l.q _ _ w0 w1
  have e:=formPer1 l.w l.q _ _ w0 w1
  cases z:d.α <;> simp only [aa,bb,z,if_true,if_false,Bool.false_eq_true,mul_one,one_mul,zero_mul] at *
     <;> omega

def sqMix := 2*K₀ l.p l.q+X₀ l.p l.p+X₀ l.q l.q-Y₀ l.p l.p
def side (d : Frame n) := d.U-d.f 1
lemma squareMix :
    (4:ℤ) ∣ l.sqMix+K₀ (side d) l.w-aa d*(-Y₀ (d.f 2) l.p+X₀ (d.f 2) l.q+d.k 3-d.m 4) := by
  have t : (4:ℤ) ∣ X₀ l.w l.w+2*K₀ l.w l.p-K₀ (side d) l.w := by
    have e:=l.pu l.w
    rw [l.hw,left,ls,d.ex,DiatomicRep.symm _ l.p l.w] at e
    unfold side
    rw [ln]
    omega
  have u : X₀ (d.f 2) l.w = -d.k 3 := by
    have e:=d.fx 2 (by decide) (by decide)
    rw [l.hw,left,ls,d.ex,d.ff 1 2 (by decide) (by decide),DiatomicRep.symm _ l.w (d.f 2)] at e
    norm_num only [Nat.reduceAdd] at e
    omega
  have m:=l.waveRows.1
  obtain ⟨a,b,c,g⟩:=l.parMix
  have e:=l.quadratic
  cases z:d.α <;> simp only [sqMix,oneRow,zeroRow,waveX,waveY,ln,rn,ls,rs,
      DiatomicRep.symm _ l.q l.p,DiatomicRep.symm _ l.p l.w,DiatomicRep.symm _ l.q l.w,
      u,aa,bb,z,if_true,if_false,Bool.false_eq_true,one_mul,zero_mul] at * <;> omega
end Lift
end
end DiatomicCube
namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Lift
variable {d : Frame n} (l : Lift d)
def midMix := X₀ d.U l.q+X₀ d.V l.p+X₀ d.V l.q-Y₀ d.U l.p+Y₀ d.V l.q
def lastMix (d : Frame n) := if d.α then
    -K₀ (d.f 1) d.U-(d.m 3-d.k 2-d.k 3+d.m 4-d.k 3-d.k 4)+d.k 3-d.m 4
  else -K₀ (d.f 1+d.f 2) d.V
lemma pairOnFrame (i : ℕ) (hi : 1 ≤ i) (hj : i≤2) :
    (4:ℤ) ∣ X₀ (d.f i) l.p+X₀ (d.f i) l.q+Y₀ (d.f i) l.q-
        (aa d*d.m (2+i)-d.k (1+i)-d.k (2+i)) := by
  have v : (4:ℤ) ∣ l.zeroRow (d.f i) := by
    interval_cases i
    · exact l.waveRows.2.1
    · exact l.waveRows.2.2
  have f:=d.fx i hi (by omega)
  have g:=d.fy i hi (by omega)
  rw [l.hw,left,ls,d.ex,d.ff 1 i (by decide) (by omega)] at f
  rw [l.hw,left,ls,d.ey,d.ff 2 i (by decide) (by omega)] at g
  rw [zeroRow,waveX,waveY,ln,ln,ln,ls,d.xx 2 i (by decide) (by omega),
      DiatomicRep.symm _ l.p (d.f i),DiatomicRep.symm _ l.q (d.f i),
      DiatomicRep.symm (DiatomicRep.A 1) l.q (d.f i)] at v
  omega

lemma mid :
    (4:ℤ) ∣ l.midMix+aa d*(-Y₀ (d.f 2) l.p+X₀ (d.f 2) l.q+d.k 3-d.m 4)-lastMix d := by
  have a:=d.ex l.q
  have b:=d.ey l.q
  have c:=d.ex l.p
  have g:=d.ey l.p
  obtain ⟨u,v⟩:=adjacent l.adj l.p
  obtain ⟨w,y⟩:=adjacent l.adj l.q
  have j:=d.sx 2 (by decide) l.q
  have k:=l.kq 1 le_rfl (by decide)
  have m:=l.kq 2 (by decide) (by decide)
  have o:=l.kp 1 le_rfl (by decide)
  have p:=l.kp 2 (by decide) (by decide)
  have s:=l.pairOnFrame 1 le_rfl (by decide)
  have t:=l.pairOnFrame 2 (by decide) le_rfl
  rw [DiatomicRep.symm _ d.V _,DiatomicRep.symm _ l.q _] at k m
  rw [DiatomicRep.symm _ d.U _,DiatomicRep.symm _ l.p _] at o p
  have pp:=d.p l.p
  have pq:=d.p l.q
  obtain ⟨hp,_,hq,_⟩:=l.moments
  cases z:d.α <;> simp only [midMix,aa,lastMix,z,if_true,if_false,Bool.false_eq_true,one_mul,zero_mul,
    Frame.U,Frame.V,left,right,Nat.reduceAdd] at * <;> omega

lemma together :
    (16:ℤ) ∣ 4*(l.sqMix+l.midMix)-2*K₀ (side d) (ww d)-4*lastMix d := by
  have e (i : ℕ) (hi : 1 ≤ i) (hj : i≤3) :
      K₀ (d.f i) (ww d)+2*K₀ (d.f i) l.w=0 := by
    have h:=d.kr (d.f i)
    rw [d.f0 i hi hj,mul_zero,DiatomicRep.symm _ d.r _,l.hw,right,rs] at h
    exact h
  have a : K₀ (side d) (ww d)+2*K₀ (side d) l.w=0 := by
    have v:=e 2 (by decide) (by decide)
    have q:=e 3 (by decide) le_rfl
    cases z:d.α <;> simp only [side,Frame.U,z,if_true,if_false,Bool.false_eq_true,ln,left] <;> omega
  have y:=l.squareMix
  have z:=l.mid
  omega
end Lift
end
end DiatomicCube
namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Scheme
def shortA (b : Base n) :=
  4*K₀ b.r b.v+2*K₀ b.u b.v+2*X₀ b.u b.v+X₀ b.v b.v+3*Y₀ b.u b.u+
  4*Y₀ b.u b.v-3*Y₀ b.v b.v+32
def shortB (b : Base n) :=
  2*X₀ b.u b.t+2*X₀ b.v b.t+4*Y₀ b.u b.v+2*Y₀ b.v b.t+Y₀ b.t b.t
end Scheme
namespace Lift
open Scheme
variable {d : Frame n} (l : Lift d)
def alphaPart (d : Frame n) :=
  -Y₀ (ww d) (ww d)-2*K₀ d.U d.V+2*X₀ d.U d.V+X₀ d.V d.V+
  3*Y₀ d.U d.U+4*Y₀ d.U d.V-3*Y₀ d.V d.V+4*(aa d*d.m 4)
def betaPart (d : Frame n) :=
  X₀ d.U (sc d)+X₀ d.V (sc d)+Y₀ d.U d.V+Y₀ d.V (sc d)+Y₀ (sc d) (sc d)

lemma scalarPair (d : Frame n) :
    (16:ℤ) ∣ alphaPart d+2*K₀ (side d) (ww d)+4*lastMix d ∧ (4:ℤ) ∣ betaPart d := by
  have h2:=d.d2
  have h3:=d.d3
  have h4:=d.d4
  have h5:=d.d5
  have h6:=d.d6
  have hs:=d.ds
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  have a:=d.m0 2
  have b:=d.m0 3
  cases f:d.α <;> simp only [aa,bb,f,Bool.false_eq_true,if_true,if_false,Nat.reduceAdd]
    at h3 e2 e3 e4 e5
  all_goals
    simp only [alphaPart,betaPart,side,lastMix,ln,Frame.U,Frame.V,aa,bb,sc,ww,f,Bool.false_eq_true,if_true,if_false,
      left,right,ls,rs,mul_zero,zero_mul,mul_one,one_mul,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd]
    omega

lemma kCross :
    (32:ℤ) ∣ K₀ d.U d.V+2*K₀ l.p d.V ∧ (32:ℤ) ∣ K₀ d.U d.V+2*K₀ d.U l.q := by
  have p:=l.kp 2 (by decide) (by decide)
  have q:=l.kp 3 (by decide) le_rfl
  have a:=l.kq 1 le_rfl (by decide)
  have b:=l.kq 2 (by decide) (by decide)
  have c:=l.kq 3 (by decide) le_rfl
  constructor
  · unfold Frame.V
    split <;> (try simp only [right]) <;> omega
  · rw [DiatomicRep.symm _ d.U d.V,DiatomicRep.symm _ d.U l.q]
    unfold Frame.U
    split <;> simp only [right] <;> omega

lemma shortAok : (64:ℤ) ∣ shortA l.base := by
  have j:=l.qv d.r
  rw [DiatomicRep.symm (DiatomicRep.B 0) d.V d.r,
    DiatomicRep.symm (DiatomicRep.B 0) l.q d.r,l.yrr] at j
  obtain ⟨u0,u1⟩:=l.kCross
  have q:=l.quadratic
  have c:=l.parMix.2.1
  have a:=l.together
  have g:=(scalarPair d).1
  have h : (16:ℤ) ∣ alphaPart d + 4*(l.sqMix+l.midMix) := by omega
  clear g a
  have p1 : (2:ℤ) ∣ Y₀ d.U l.q := by
    have t1:=d.sy 1 (by decide) l.q
    have t2:=d.sy 2 (by decide) l.q
    have t3:=d.sy 3 (by decide) l.q
    unfold Frame.U
    split <;> rw [left] <;> omega
  have p2 : (2:ℤ) ∣ Y₀ d.V l.p := by
    have t2:=d.sy 2 (by decide) l.p
    have t3:=d.sy 3 (by decide) l.p
    unfold Frame.V
    split <;> (try simp only [left]) <;> omega
  simp only [alphaPart,sqMix,midMix,shortA,base,u,v,ls,rs,left,right,
    DiatomicRep.symm (DiatomicRep.A 0) l.p d.V,DiatomicRep.symm (DiatomicRep.A 1) l.p d.V,
    DiatomicRep.symm _ l.q d.V,DiatomicRep.symm _ l.p d.U] at h ⊢
  omega

lemma shortBok : (64:ℤ) ∣ shortB l.base := by
  have g:=(scalarPair d).2
  have a1:=d.sx 1 (by decide) l.p
  have a3:=d.sx 3 (by decide) l.p
  have b1:=d.sx 1 (by decide) l.q
  have b3:=d.sx 3 (by decide) l.q
  have c1:=d.sy 1 (by decide) l.q
  have c2:=d.sy 2 (by decide) l.q
  have c3:=d.sy 3 (by decide) l.q
  have f2:=d.sy 2 (by decide) l.p
  have f3:=d.sy 3 (by decide) l.p
  cases z:d.α <;>
    simp only [betaPart,shortB,base,u,v,t,sc,bb,z,Frame.U,Frame.V,if_true,if_false,
      Bool.false_eq_true,ls,rs,left,right,zero_mul,one_mul,mul_zero,mul_one,
      DiatomicRep.symm _ l.p (d.f 1),DiatomicRep.symm _ l.p (d.f 2),DiatomicRep.symm _ l.p (d.f 3),
      DiatomicRep.symm _ l.q (d.f 1),DiatomicRep.symm _ l.q (d.f 3)] at g ⊢ <;> omega
end Lift
end
end DiatomicCube
namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Scheme
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
variable (b : Base n)

lemma pulse (h : Law b) (g : Bits b) (ht : (64:ℤ) ∣ K₀ b.u b.t)
    (hv : (64:ℤ) ∣ K₀ b.v b.t) (hs : (64:ℤ) ∣ K₀ b.t b.t)
    (sa : (64:ℤ) ∣ sumA b) (sb : (64:ℤ) ∣ shortA b) (sc : (64:ℤ) ∣ shortB b) :
    (64:ℤ) ∣ a5 b-a3 b+2*c3 b-32 ∧ (64:ℤ) ∣ b5 b-b3 b-4*c3 b := by
  obtain ⟨k00,k01,k02,k03,k11,k12,k13,k22,k23,k33,a11,a12,a13,a22,a23,a33,d11,d12,d13,d22,d23,d33,lo,hi⟩:=g
  have ar0:=h.ar b.r
  rw [DiatomicRep.symm _ b.u b.r] at ar0
  have ar1:=h.ar b.u
  have ar2:=h.ar b.v
  have ar3:=h.ar b.t
  have dr0:=h.dr b.r
  rw [DiatomicRep.symm _ b.v b.r] at dr0
  have dr1:=h.dr b.u
  rw [DiatomicRep.symm _ b.v b.u] at dr1
  have dr2:=h.dr b.v
  have dr3:=h.dr b.t
  have p : (16:ℤ) ∣ X₀ b.u b.u + Y₀ b.v b.v := by omega
  have t : (16:ℤ) ∣ X₀ b.v b.v+Y₀ b.u b.u+Y₀ b.v b.v := by omega
  clear lo k13 k23 k33
  obtain ⟨var0,har0⟩:=ar0
  rw [sub_eq_iff_eq_add] at har0
  obtain ⟨var1,har1⟩:=ar1
  rw [sub_eq_iff_eq_add] at har1
  obtain ⟨var2,har2⟩:=ar2
  rw [sub_eq_iff_eq_add] at har2
  obtain ⟨var3,har3⟩:=ar3
  rw [sub_eq_iff_eq_add] at har3
  obtain ⟨vdr0,hdr0⟩:=dr0
  rw [sub_eq_iff_eq_add] at hdr0
  obtain ⟨vdr1,hdr1⟩:=dr1
  rw [sub_eq_iff_eq_add] at hdr1
  obtain ⟨vdr2,hdr2⟩:=dr2
  rw [sub_eq_iff_eq_add] at hdr2
  obtain ⟨vdr3,hdr3⟩:=dr3
  rw [sub_eq_iff_eq_add] at hdr3
  obtain ⟨vk00,hk00⟩:=k00
  rw [sub_eq_iff_eq_add] at hk00
  obtain ⟨vk01,hk01⟩:=k01
  rw [sub_eq_iff_eq_add] at hk01
  obtain ⟨vk02,hk02⟩:=k02
  rw [sub_eq_iff_eq_add] at hk02
  obtain ⟨vk11,hk11⟩:=k11
  obtain ⟨vk12,hk12⟩:=k12
  obtain ⟨vht,hht⟩:=ht
  obtain ⟨vk22,hk22⟩:=k22
  obtain ⟨vhv,hhv⟩:=hv
  obtain ⟨vhs,hhs⟩:=hs
  obtain ⟨va11,ha11⟩:=a11
  obtain ⟨va12,ha12⟩:=a12
  obtain ⟨va13,ha13⟩:=a13
  obtain ⟨va22,ha22⟩:=a22
  obtain ⟨va23,ha23⟩:=a23
  obtain ⟨va33,ha33⟩:=a33
  obtain ⟨vd11,hd11⟩:=d11
  obtain ⟨vd12,hd12⟩:=d12
  obtain ⟨vd13,hd13⟩:=d13
  obtain ⟨vd22,hd22⟩:=d22
  obtain ⟨vd23,hd23⟩:=d23
  obtain ⟨vd33,hd33⟩:=d33

  rw [evala3,evala5,evalb3,evalb5,evalc3]
  unfold sumA at sa
  unfold shortA at sb
  unfold shortB at sc
  refine ⟨addBack (dvd_sub (dvd_neg.mpr sb) sa) ?_,addBack (dvd_sub (dvd_sub hi sa) sc) ?_⟩
  all_goals
      clear sa sb sc hi p t
      simp only [har0,har1,har2,har3,hdr0,hdr1,hdr2,
      hdr3,hk00,hk01,hk02,hk11,hk12,hht,
      hk22,hhv,hhs,ha11,ha12,ha13,ha22,
      ha23,ha33,hd11,hd12,hd13,hd22,hd23,
      hd33,k03]
      clear har0 har1 har2 har3 hdr0 hdr1 hdr2 hdr3 hk00 hk01 hk02 hk11 hk12 hht hk22 hhv hhs ha11 ha12 ha13 ha22 ha23 ha33 hd11 hd12 hd13 hd22 hd23 hd33 k03
      omega

end Scheme
end
end DiatomicCube
namespace DiatomicBeat
open DiatomicRay DiatomicRep DiatomicCube DiatomicCube.Scheme DiatomicBatch Matrix
noncomputable section
set_option maxRecDepth 4500
set_option maxHeartbeats 1600000
variable {n : ℕ}
lemma unit6 {L : ℤ} (ho : ¬2 ∣ L) : IsUnit (L:ZMod 64) := by
  simpa using (unit9 ho).map (ZMod.castHom (by decide : 64 ∣ 512) (ZMod 64))

lemma scaled (i j : Fin n) (L g : ℤ) (ho : ¬2 ∣ (full n).det)
    (h : (64:ℤ) ∣ (full n).det*g - L^2*(full n).adjugate i j) :
    (L:ZMod 64)^2*(DiatomicState.K 5 n)⁻¹ i j = g := by
  let f:=Int.castRingHom (ZMod 64)
  have t : f.mapMatrix (full n)=DiatomicState.K 5 n := by
    ext u v
    simp [full,f,DiatomicState.K,RingHom.mapMatrix_apply,LUMoment.hankel,DiatomicRep.b]
  have u : f ((full n).adjugate i j)=(DiatomicState.K 5 n).adjugate i j := by
    rw [←t,←RingHom.map_adjugate];rfl
  have c : f (full n).det=(DiatomicState.K 5 n).det := by rw [RingHom.map_det,t]
  have e:= (CharP.intCast_eq_zero_iff (ZMod 64) 64 _).mpr h
  change f _=0 at e
  rw [map_sub,map_mul,map_mul,map_pow,c,u,sub_eq_zero] at e
  have r : IsUnit (DiatomicState.K 5 n).det:=c ▸ (show IsUnit (f (full n).det) from unit6 ho)
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,mul_left_comm]
  change _ * (f L ^2 * _) = _
  rw [←e,←mul_assoc,Ring.inverse_mul_cancel _ r,one_mul]
  rfl

def atCorner (p n : ℕ) (hn : 2≤n) (i j : Fin 2) :=
  (DiatomicState.K p n)⁻¹ ⟨i.val,by omega⟩ ⟨j.val,by omega⟩

lemma consSix {d : Frame n} (l : Lift d) (i : ℕ) (hn : 2 ≤ size n i) (h4 : size n i%4=0)
    (x y : Tree i) (sx : solve i x 1 0=true) (sy : solve i y 0 1=true) :
    let v:=(l.base.L:ZMod 64)^2
    let k:=atCorner 5 (size n i) hn
    v*k 0 0 = (face l.base i x x 0 0:ℤ) ∧
    v*k 0 1 = (face l.base i x y 0 1:ℤ) ∧
    v*k 1 1 = (face l.base i y y 1 1:ℤ) := by
  let a : Fin (size n i):=⟨0,by omega⟩
  let b : Fin (size n i):=⟨1,by omega⟩
  let X:=pack l.base i x
  let Y:=pack l.base i y
  have hx : good X l.base.L 0:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sx z
  have hy : good Y l.base.L 1:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sy z
  have ho:=oddD h4
  have A:=near64 a a X X hx hx ho
  have B:=near64 a b X Y hx hy ho
  have C:=near64 b b Y Y hy hy ho
  have g0 : 0<size n i:=by omega
  have g1 : 1<size n i:=by omega
  have eA : joint l.base.L X X a a=jentry l.base.L X X 0 0 := by simp [joint,jentry,atN,a,g0];ring
  have eB : joint l.base.L X Y a b=jentry l.base.L X Y 0 1 := by simp [joint,jentry,atN,a,b,g0,g1];ring
  have eC (w : Z (size n i)) : joint l.base.L Y w b b=jentry l.base.L Y w 1 1 :=
    by simp [joint,jentry,atN,b,g1];ring
  rw [eC] at C
  rw [eA] at A
  rw [eB] at B
  refine ⟨scaled a a _ _ ho (A),
          scaled a b _ _ ho (B),?_⟩
  exact scaled b b _ _ ho C
end
end DiatomicBeat

namespace DiatomicBeat
open DiatomicRay DiatomicRep DiatomicCube DiatomicCube.Scheme DiatomicBatch
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000
lemma doneSix (m a : ℕ) (ha : 3≤a) :
    let C:=corner 5 m
    C (a+2) 0 0 - C a 0 0+2*C a 1 1=32 ∧ C (a+2) 0 1 - C a 0 1=4*C a 1 1 := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le' ha
  let k:=2^s*(m+1)-1
  have hk : k+1=2^s*(m+1):=Nat.sub_add_cancel (show 0<2^s*(m+1) by positivity)
  obtain ⟨d,hd⟩:=alignedFrame k
  obtain ⟨l⟩:=lifted d hd
  let b:=l.base
  obtain ⟨ht,hv,hs⟩:=l.kExtra
  have x:=pulse b l.law (l.gram l.low l.high) ht hv hs l.sumD.1 l.shortAok l.shortBok
  have f:=consSix l 3 (by simp only [size];omega) (by simp only [size];omega) x3 y3 validx3 validy3
  have g:=consSix l 5 (by simp only [size];omega) (by simp only [size];omega) x5 y5 validx5 validy5
  have e (r : ℕ) : order m (s+r+1)=4*(2^s*2^(r+1))*(m+1) := by
    unfold order;rw [add_assoc,pow_add];ring
  have t : 8*k+8=8*(2^s*(m+1)) := by omega
  simp only [show size (8*k+8) 3=order m (s+3+1) by rw [e];simp only [size,t];ring] at f
  simp only [show size (8*k+8) 5=order m (s+5+1) by rw [e];simp only [size,t];ring] at g
  let u:=(l.base.L:ZMod 64)^2
  let C:=corner 5 m
  have p : u*C (s+3) 0 0=a3 b:=f.1
  have q : u*C (s+3) 0 1=b3 b:=f.2.1
  have z : u*C (s+3) 1 1=c3 b:=f.2.2
  have r : u*C (s+5) 0 0=a5 b:=g.1
  have v : u*C (s+5) 0 1=b5 b:=g.2.1
  have o:=(unit6 (L:=l.base.L) d.odd).pow 2
  have w : u*32=32 := by
    have ho : ¬ (2:ℤ) ∣ l.base.L:=d.odd
    obtain ⟨y,h⟩:=(show (2:ℤ) ∣ l.base.L-1 by omega)
    rw [sub_eq_iff_eq_add] at h
    unfold u
    rw [h]
    push_cast
    have c : (64:ZMod 64)=0:=by decide
    linear_combination (2*(y:ZMod 64)^2+2*y)*c
  have f1:=(CharP.intCast_eq_zero_iff (ZMod 64) 64 _).mpr x.1
  have f2:=(CharP.intCast_eq_zero_iff (ZMod 64) 64 _).mpr x.2
  push_cast at f1 f2
  change C (s+5) 0 0 - C (s+3) 0 0+2*C (s+3) 1 1=32 ∧
    C (s+5) 0 1 - C (s+3) 0 1=4*C (s+3) 1 1
  constructor <;> apply o.mul_right_inj.mp
  · change u*_ = u*_
    rw [mul_add,mul_sub,mul_left_comm u 2,r,p,z,w]
    exact sub_eq_zero.mp f1
  · change u*_ = u*_
    rw [mul_sub,mul_left_comm u 4,v,q,z]
    exact sub_eq_zero.mp f2
end
end DiatomicBeat

theorem stern_diatomic_inverse_corner_first_row (m a : ℕ) (ha : 3≤a) :
    let C:=DiatomicBatch.corner 5 m
    C (a+2) 0 0 - C a 0 0+2*C a 1 1=32 ∧ C (a+2) 0 1 - C a 0 1=4*C a 1 1 := by
  exact DiatomicBeat.doneSix m a ha
