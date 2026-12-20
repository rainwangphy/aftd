import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondDifference
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedFilterModEight
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_filtered_step_two_curvature

Topic: elementary_number_theory   Node: 1ae83f05ff18

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

For each natural number m let n = 64*(m+1). Use the fixed natural-number sequence s = sternDiatomic. At every natural j, FIRST compute the natural number floor((s(j)+s(j+1)+s(j+2))/2) by natural-number addition and natural-number division, THEN cast that natural number to ZMod 512 to obtain b(j). Define H(h,t) in ZMod 512 as the determinant of the t by t matrix with entry b(i+j+h) at zero-based indices 0 ≤ i,j < t. Let R(t) = H(4,t−2) * Ring.inverse (H(0,t)), using natural-number subtraction in the size. The claimed identity in ZMod 512 is R(16*n) − 2*R(4*n) + R(n) = 0.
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

namespace Scheme
set_option maxRecDepth 6000

def Coord (a : Bool) : C × C :=
  if a then ((2,1,0,0),(0,0,1,0)) else ((2,1,1,0),(2,1,0,0))
def halfP (p : Z n) (i : ℕ) : Prop :=
  ∀ z, (4:ℤ) ∣ X₀ p z ∧ (4:ℤ) ∣ Y₀ p z ∧ (4:ℤ) ∣ K₀ p z-2*ev s z i
def tw (w : Z n) : Prop := ∀ z, (4:ℤ) ∣ 2*K₀ z z-K₀ w z
lemma coordBase {d : Frame n} (l : Lift d) :
    halfP (l.base.col (Coord d.α).1) 0 ∧ halfP (l.base.col (Coord d.α).2) 1 := by
  constructor <;> intro z
  all_goals
    have a:=d.p z
    have b:=d.q z
    have f:=d.sx 1 (by decide) z
    have g:=d.sx 2 (by decide) z
    have h:=d.sx 3 (by decide) z
    have e:=d.sy 1 (by decide) z
    have i:=d.sy 2 (by decide) z
    have j:=d.sy 3 (by decide) z
    cases ha:d.α <;>
      simp only [Base.col,Coord,ha,Bool.false_eq_true,if_true,if_false,Lift.base,Lift.u,Lift.v,l.hw,
        Frame.U,Frame.V,left,ls] <;> omega
lemma coordUp (p q : Z n) (hp : halfP p 0) (hq : halfP q 1) :
    halfP (zip (p+q) p) 0 ∧ halfP (zip q (p+q)) 1 := by
  constructor <;> intro z
  all_goals
    obtain ⟨x,y,rfl⟩:=unzip z
    obtain ⟨a,b,c⟩:=hp x
    obtain ⟨e,f,g⟩:=hp y
    obtain ⟨h,i,j⟩:=hq x
    obtain ⟨k,u,v⟩:=hq y
    have r:=splitEv x y 0
    norm_num only [Nat.reduceAdd,Nat.reduceMul] at r
    simp only [xz,yz,kz,left,r.1,r.2]
    omega
lemma coordTw (p q : Z n) (hp : halfP p 0) (hq : halfP q 1) : tw (p+q) := by
  intro z
  have a:=(hp z).2.2
  have b:=(hq z).2.2
  have c:=par z
  have t:=ev2 z 0
  norm_num only [Nat.reduceAdd] at t
  rw [left]
  omega

def coeff (a : Bool) : (k : ℕ) → Tree k × Tree k
  | 0 => Coord a
  | k+1 =>
    let (p,q) := coeff a k
    ((add k p q,p),(q,add k p q))
def chi (a : Bool) (k : ℕ) := add k (coeff a k).1 (coeff a k).2
lemma chiOk {d : Frame n} (l : Lift d) (k : ℕ) :
    tw (pack l.base k (chi d.α k)) := by
  have h (j : ℕ) : halfP (pack l.base j (coeff d.α j).1) 0 ∧
      halfP (pack l.base j (coeff d.α j).2) 1 := by
    induction j with
    | zero => exact coordBase l
    | succ j ih =>
      simp only [coeff,pack,packAdd]
      exact coordUp _ _ ih.1 ih.2
  rw [chi,packAdd]
  exact coordTw _ _ (h k).1 (h k).2

def treeDec : (k : ℕ) → DecidableEq (Tree k)
  | 0 => inferInstanceAs (DecidableEq C)
  | k+1 =>
    letI : DecidableEq (Tree k) := treeDec k
    inferInstanceAs (DecidableEq (Tree k × Tree k))

def tweak (a : Bool) (k : ℕ) (y : Tree k) :=
  let x:=add k (chi a k) (chi a k)
  add k y (add k x x)
lemma packT (b : Base n) (a : Bool) (k : ℕ) (y : Tree k) :
    pack b k (tweak a k y)=pack b k y+(4:ℤ) • pack b k (chi a k) := by
  simp only [tweak,packAdd]
  abel

variable {L : ℤ}
lemma near128 (j : Fin n) (y c : Z n) (hy : good y L j.val) (hc : tw c)
    (ho : ¬2 ∣ (full n).det) :
    (128:ℤ) ∣ (full n).det*joint L y (y+(4:ℤ) • c) j j-L^2*(full n).adjugate j j := by
  obtain ⟨t,ht⟩:=exact8 j y hy
  let D:=(full n).det
  have a : sol L j=D • y+(4:ℤ) • ((2:ℤ) • t) := by rw [smul_smul];exact ht
  have b : sol L j=D • (y+(4:ℤ) • c)+(4:ℤ) • ((2:ℤ) • t-D • c) := by
    rw [a,smul_add,smul_sub,smul_comm D (4:ℤ)]
    abel
  have h:=hc t
  have g : (4:ℤ) ∣ 2*K₀ t t-D*K₀ c t := by
    have e : (2:ℤ) ∣ 1-D := by unfold D;omega
    have f : (2:ℤ) ∣ K₀ c t := by omega
    have u:=mul_dvd_mul e f
    rw [sub_mul,one_mul] at u
    omega
  apply cancel ho 7
  rw [identity _ _ _ _ _ _ a b,ls,rn,rs,rs,DiatomicRep.symm _ t c]
  change (128:ℤ) ∣ -16*(2*(2*K₀ t t-D*K₀ c t))
  rw [←mul_assoc]
  exact mul_dvd_mul (show (32:ℤ) ∣ -16*2 by decide) g
end Scheme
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
set_option maxHeartbeats 12000000
def sumA (b : Base n) :=
  4*X₀ b.u b.u+20*X₀ b.u b.v+34*X₀ b.u b.t+44*X₀ b.v b.v+31*X₀ b.t b.t+
  38*Y₀ b.u b.t+28*Y₀ b.v b.v+2*Y₀ b.v b.t+45*Y₀ b.t b.t
def sumL (b : Base n) :=
  84*X₀ b.u b.u+120*X₀ b.u b.v+100*X₀ b.u b.t+100*X₀ b.v b.v+30*X₀ b.t b.t+
  92*Y₀ b.v b.v+61*Y₀ b.t b.t
def sumR (b : Base n) :=
  64+56*X₀ b.u b.u+44*X₀ b.v b.v+30*X₀ b.t b.t+
  20*Y₀ b.u b.t+68*Y₀ b.v b.t+61*Y₀ b.t b.t
end Scheme
open Scheme
namespace Lift
variable {d : Frame n} (l : Lift d)
lemma kExtra :
    (64:ℤ) ∣ K₀ l.base.u l.base.t ∧ (64:ℤ) ∣ K₀ l.base.v l.base.t ∧
    (64:ℤ) ∣ K₀ l.base.t l.base.t := by
  have a:=l.law.ar l.base.t
  have b:=l.law.dr l.base.t
  have x:=d.fx 1 (by decide) (by decide)
  have y:=d.fx 3 (by decide) le_rfl
  have t:=d.fy 1 (by decide) (by decide)
  have v:=d.fy 3 (by decide) le_rfl
  have g:=d.d2
  have h:=d.d4
  have j:=d.d6
  cases ha:d.α <;>
    simp only [base,Lift.t,sc,bb,ha,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,
      d.ff 1 1 (by decide) (by decide),d.ff 1 3 (by decide) le_rfl,
      d.ff 3 1 le_rfl (by decide),d.ff 3 3 le_rfl le_rfl,Nat.reduceAdd] at a b ⊢ <;> omega

lemma sumTerms :
    (32:ℤ) ∣ X₀ l.base.u l.base.u - 4*X₀ d.U d.U - 16 ∧
    (16:ℤ) ∣ X₀ l.base.u l.base.v - 4*X₀ d.U d.V ∧
    (32:ℤ) ∣ X₀ l.base.u l.base.t - 8*X₀ d.U (sc d) ∧
    (32:ℤ) ∣ X₀ l.base.v l.base.v - 4*X₀ d.V d.V - 16 ∧
    X₀ l.base.t l.base.t = 16*X₀ (sc d) (sc d) ∧
    (32:ℤ) ∣ Y₀ l.base.u l.base.t - 8*Y₀ d.U (sc d) ∧
    (32:ℤ) ∣ Y₀ l.base.v l.base.v - 4*Y₀ d.V d.V - 16*aa d ∧
    (32:ℤ) ∣ Y₀ l.base.v l.base.t - 8*Y₀ d.V (sc d) ∧
    Y₀ l.base.t l.base.t = 16*Y₀ (sc d) (sc d) := by
  obtain ⟨a,b,c,e⟩:=l.moments
  have p:=formPer l.p l.p 1 _ a b
  have q:=formPer l.q l.q 1 _ c e
  have r:=formPer1 l.q l.q 1 _ c e
  have bits : (2:ℤ) ∣ X₀ l.p l.p-1 ∧ (2:ℤ) ∣ X₀ l.q l.q-1 ∧ (2:ℤ) ∣ Y₀ l.q l.q-aa d := by
    cases h:d.α <;> simp only [aa,bb,h,Bool.false_eq_true,if_false,if_true,zero_mul,one_mul] at b e p q r ⊢ <;> omega
  obtain ⟨f,g,h⟩:=bits
  obtain ⟨s1,s2,s3,s4⟩:=d.mute l.p
  obtain ⟨z1,z2,z3,z4⟩:=d.mute l.q
  obtain ⟨k1,k2⟩:=sil d l.p
  obtain ⟨k3,k4⟩:=sil d l.q
  rw [DiatomicRep.symm] at k1 k2 k3 k4
  simp only [base,u,v,t,left,right,ls,rs,DiatomicRep.symm _ l.p d.U,
    DiatomicRep.symm _ l.p d.V,DiatomicRep.symm _ l.q d.V]
  omega
set_option maxHeartbeats 4400000
lemma sumD : (64:ℤ) ∣ sumA l.base ∧
    (128:ℤ) ∣ (if d.α then sumR l.base else sumL l.base) := by
  obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9⟩:=l.sumTerms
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
    simp only [sumA,sumL,sumR,Frame.U,Frame.V,aa,bb,sc,ww,f,Bool.false_eq_true,if_true,if_false,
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
      Nat.reduceAdd] at r1 r2 r3 r4 r5 r6 r7 r8 r9 ⊢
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
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 12000000

variable (b : Base n)

def x5 : Tree 5 := ((((((2,1,0,-1),(-4,-2,-1,0)),((-2,1,-1,0),(2,1,0,-1))),(((-4,0,1,-1),(2,-1,1,0)),((2,-1,-2,0),(-4,-2,-1,0)))),((((-2,-1,1,-1),(2,-1,-2,0)),((-4,0,-1,-1),(-2,1,-1,0))),(((2,1,0,-1),(-4,0,1,-1)),((-2,-1,1,-1),(2,1,0,-1))))),(((((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))),(((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1)))),((((2,-1,-2,0),(-4,0,1,-1)),((-2,1,-1,0),(2,-1,-2,0))),(((0,0,-2,0),(-4,-2,-2,0)),((2,1,0,-1),(-3,-2,1,0))))))
lemma validx5 : solve 5 x5 1 0=true := by decide +kernel

def y5 : Tree 5 := ((((((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))),(((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1)))),((((2,1,-2,-1),(0,0,1,0)),((2,-1,-1,0),(2,1,-2,-1))),(((-4,0,-2,-1),(0,0,-2,0)),((2,-1,0,0),(1,-2,1,-1))))),(((((-2,-1,1,-1),(2,-1,-2,0)),((-4,0,-1,-1),(-2,1,-1,0))),(((2,1,0,-1),(-4,0,1,-1)),((-2,-1,1,-1),(2,1,0,-1)))),((((0,0,1,0),(-2,1,1,0)),((2,1,-2,-1),(0,-2,-1,-1))),(((-2,1,-1,0),(2,1,0,-1)),((0,-2,-1,-1),(-4,-1,-1,-1))))))
lemma validy5 : solve 5 y5 0 1=true := by decide +kernel

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def x7 : Tree 7 := ((((((((2,-1,-2,0),(-4,-2,-1,0)),((-2,-1,1,-1),(2,-1,-2,0))),(((-4,0,1,-1),(2,1,-1,-1)),((2,1,0,-1),(-4,-2,-1,0)))),((((-2,1,-1,0),(2,1,0,-1)),((-4,0,-1,-1),(-2,-1,1,-1))),(((2,-1,-2,0),(-4,0,1,-1)),((-2,1,-1,0),(2,-1,-2,0))))),(((((-4,-2,-1,0),(2,-1,1,0)),((2,1,0,-1),(-4,0,1,-1))),(((2,-1,1,0),(-2,-1,0,-1)),((-4,0,1,-1),(2,1,-1,-1)))),((((2,1,0,-1),(-4,-2,-1,0)),((-2,1,-1,0),(2,1,0,-1))),(((-4,0,1,-1),(2,-1,1,0)),((2,-1,-2,0),(-4,-2,-1,0)))))),((((((-2,-1,1,-1),(2,-1,-2,0)),((-4,0,-1,-1),(-2,1,-1,0))),(((2,1,0,-1),(-4,0,1,-1)),((-2,-1,1,-1),(2,1,0,-1)))),((((-4,-2,1,0),(-2,1,-1,0)),((-2,-1,0,-1),(-4,0,-1,-1))),(((-2,1,-1,0),(2,1,0,-1)),((-4,0,-1,-1),(-2,-1,1,-1))))),(((((2,-1,-2,0),(-4,0,1,-1)),((-2,1,-1,0),(2,-1,-2,0))),(((-4,-2,-1,0),(2,-1,1,0)),((2,1,0,-1),(-4,0,1,-1)))),((((-2,-1,1,-1),(2,1,0,-1)),((-4,-2,1,0),(-2,1,-1,0))),(((2,-1,-2,0),(-4,-2,-1,0)),((-2,-1,1,-1),(2,-1,-2,0))))))),(((((((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))),(((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1)))),((((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))),(((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))))),(((((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1))),(((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0)))),((((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))),(((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1)))))),((((((2,1,0,-1),(-4,0,1,-1)),((-2,-1,1,-1),(2,1,0,-1))),(((-4,-2,-1,0),(2,1,-1,-1)),((2,-1,-2,0),(-4,0,1,-1)))),((((-2,1,-1,0),(2,-1,-2,0)),((-4,-2,1,0),(-2,-1,1,-1))),(((2,1,0,-1),(-4,-2,-1,0)),((-2,1,-1,0),(2,1,0,-1))))),(((((0,0,-2,0),(-4,-2,-2,0)),((-4,-2,0,0),(0,0,-2,0))),(((-4,-2,-2,0),(-4,-2,0,0)),((0,0,-2,0),(-4,-2,-2,0)))),((((2,-1,-2,0),(-4,-2,-1,0)),((-2,-1,1,-1),(2,-1,-2,0))),(((0,-2,0,-1),(-4,0,0,-1)),((2,1,0,-1),(-3,0,-1,-1))))))))
lemma validx7 : solve 7 x7 1 0=true := by decide +kernel

def y7 : Tree 7 := ((((((((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))),(((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1)))),((((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1))),(((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))))),(((((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))),(((-4,0,0,-1),(-4,-2,0,0)),((0,-2,0,-1),(-4,0,0,-1)))),((((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))),(((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1)))))),((((((2,-1,0,0),(0,0,1,0)),((2,1,1,-1),(2,-1,0,0))),(((0,-2,-1,-1),(-2,-1,-1,-1)),((2,1,-2,-1),(0,0,1,0)))),((((2,-1,-1,0),(2,1,-2,-1)),((0,-2,1,-1),(2,1,1,-1))),(((2,-1,0,0),(0,-2,-1,-1)),((2,-1,-1,0),(2,-1,0,0))))),(((((-4,0,-2,-1),(0,0,-2,0)),((-4,0,0,-1),(-4,0,-2,-1))),(((0,0,-2,0),(-4,0,0,-1)),((-4,0,-2,-1),(0,0,-2,0)))),((((2,1,-2,-1),(0,-2,-1,-1)),((2,1,1,-1),(2,1,-2,-1))),(((-4,-2,0,0),(0,-2,0,-1)),((2,-1,0,0),(1,0,-1,0))))))),(((((((-2,-1,1,-1),(2,-1,-2,0)),((-4,0,-1,-1),(-2,1,-1,0))),(((2,1,0,-1),(-4,0,1,-1)),((-2,-1,1,-1),(2,1,0,-1)))),((((-4,-2,1,0),(-2,1,-1,0)),((-2,-1,0,-1),(-4,0,-1,-1))),(((-2,1,-1,0),(2,1,0,-1)),((-4,0,-1,-1),(-2,-1,1,-1))))),(((((2,-1,-2,0),(-4,0,1,-1)),((-2,1,-1,0),(2,-1,-2,0))),(((-4,-2,-1,0),(2,-1,1,0)),((2,1,0,-1),(-4,0,1,-1)))),((((-2,-1,1,-1),(2,1,0,-1)),((-4,-2,1,0),(-2,1,-1,0))),(((2,-1,-2,0),(-4,-2,-1,0)),((-2,-1,1,-1),(2,-1,-2,0)))))),((((((0,-2,-1,-1),(-2,1,1,0)),((2,-1,0,0),(0,0,1,0))),(((-2,1,1,0),(-2,1,0,0)),((0,0,1,0),(-2,-1,-1,-1)))),((((2,-1,0,0),(0,-2,-1,-1)),((2,-1,-1,0),(2,-1,0,0))),(((0,0,1,0),(-2,1,1,0)),((2,1,-2,-1),(0,-2,-1,-1))))),(((((-2,1,-1,0),(2,1,0,-1)),((-4,0,-1,-1),(-2,-1,1,-1))),(((2,-1,-2,0),(-4,0,1,-1)),((-2,1,-1,0),(2,-1,-2,0)))),((((0,0,1,0),(-2,-1,-1,-1)),((2,-1,0,0),(0,-2,-1,-1))),(((-2,-1,1,-1),(2,-1,-2,0)),((0,-2,-1,-1),(-4,1,1,0))))))))
lemma validy7 : solve 7 y7 0 1=true := by decide +kernel

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zL3 : Tree 3 := ((((36,18,4,0),(56,26,16,-1)),((66,31,12,0),(57,28,19,0))),(((54,27,9,-1),(66,31,18,0)),((56,26,11,-1),(36,21,17,0))))
lemma equalzL3 : tweak false 3 y3=zL3 := by decide +kernel

def rawcL3 : G := (((-3790,-1821,-943,27),(-2585,-1344,-1003,2),(-2503,-1251,-842,10),(-1565,-794,-542,4)),((-2271,-1088,-433,22),(-3704,-1740,-448,43),(1279,632,456,-6),(-746,-341,-6,11)),((-3277,-1589,-842,22),(-9621,-4640,-2292,75),(-1746,-828,-296,17),(-3354,-1613,-767,27)))
lemma certifycL3 : table 3 y3 zL3=rawcL3 := by decide +kernel

def cL3 := face b 3 y3 zL3 1 1
lemma evalcL3 : cL3 b =
    (3842)*K₀ b.r b.r+(4432)*K₀ b.r b.u+(3456)*K₀ b.r b.v+(1536)*K₀ b.r b.t+
    (1344)*K₀ b.u b.u+(2254)*K₀ b.u b.v+(792)*K₀ b.u b.t+(842)*K₀ b.v b.v+
    (532)*K₀ b.v b.t+(-4)*K₀ b.t b.t+(2271)*X₀ b.r b.r+(4792)*X₀ b.r b.u+
    (-846)*X₀ b.r b.v+(724)*X₀ b.r b.t+(1740)*X₀ b.u b.u+(-184)*X₀ b.u b.v+
    (298)*X₀ b.u b.t+(-456)*X₀ b.v b.v+(12)*X₀ b.v b.t+(-11)*X₀ b.t b.t+
    (3277)*Y₀ b.r b.r+(11210)*Y₀ b.r b.u+(2588)*Y₀ b.r b.v+(3332)*Y₀ b.r b.t+
    (4640)*Y₀ b.u b.u+(3120)*Y₀ b.u b.v+(1538)*Y₀ b.u b.t+(296)*Y₀ b.v b.v+
    (750)*Y₀ b.v b.t+(-27)*Y₀ b.t b.t := by
  simp only [cL3,face,jentry,tableEval,certifycL3,fstVal,nxtVal]
  simp only [y3,zL3,rawcL3,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zR3 : Tree 3 := ((((4,2,16,0),(32,14,12,-1)),((26,11,20,0),(41,20,7,0))),(((14,7,21,-1),(42,19,10,0)),((24,10,15,-1),(28,17,5,0))))
lemma equalzR3 : tweak true 3 y3=zR3 := by decide +kernel

def rawcR3 : G := (((-1942,-897,-899,27),(-1961,-1032,-299,2),(-1703,-851,-378,10),(-1077,-550,-234,4)),((-847,-376,-705,22),(-824,-300,-1444,43),(951,468,148,-6),(22,43,-390,11)),((-1709,-805,-762,22),(-4637,-2148,-2436,75),(-578,-244,-580,17),(-1546,-709,-887,27)))
lemma certifycR3 : table 3 y3 zR3=rawcR3 := by decide +kernel

def cR3 := face b 3 y3 zR3 1 1
lemma evalcR3 : cR3 b =
    (1954)*K₀ b.r b.r+(2864)*K₀ b.r b.u+(2624)*K₀ b.r b.v+(1048)*K₀ b.r b.t+
    (1032)*K₀ b.u b.u+(1150)*K₀ b.u b.v+(548)*K₀ b.u b.t+(378)*K₀ b.v b.v+
    (224)*K₀ b.v b.t+(-4)*K₀ b.t b.t+(847)*X₀ b.r b.r+(1200)*X₀ b.r b.u+
    (-246)*X₀ b.r b.v+(-44)*X₀ b.r b.t+(300)*X₀ b.u b.u+(976)*X₀ b.u b.v+
    (-86)*X₀ b.u b.t+(-148)*X₀ b.v b.v+(396)*X₀ b.v b.t+(-11)*X₀ b.t b.t+
    (1709)*Y₀ b.r b.r+(5442)*Y₀ b.r b.u+(1340)*Y₀ b.r b.v+(1524)*Y₀ b.r b.t+
    (2148)*Y₀ b.u b.u+(2680)*Y₀ b.u b.v+(634)*Y₀ b.u b.t+(580)*Y₀ b.v b.v+
    (870)*Y₀ b.v b.t+(-27)*Y₀ b.t b.t := by
  simp only [cR3,face,jentry,tableEval,certifycR3,fstVal,nxtVal]
  simp only [y3,zR3,rawcR3,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def rawa5 : G := (((9542,4293,2100,3167),(4293,1918,943,1430),(2100,943,544,707),(3167,1430,707,1014)),((-2409,-1218,-291,-30),(-1218,-633,-150,-134),(-291,-150,-33,148),(-30,-134,148,334)),((6828,2601,2104,3253),(2601,961,839,1266),(2104,839,646,950),(3253,1266,950,1406)))
lemma certifya5 : table 5 x5 x5=rawa5 := by decide +kernel

def a5 := face b 5 x5 x5 0 0
lemma evala5 : a5 b =
    (-9538)*K₀ b.r b.r+(-8584)*K₀ b.r b.u+(-4200)*K₀ b.r b.v+(-6336)*K₀ b.r b.t+
    (-1918)*K₀ b.u b.u+(-1886)*K₀ b.u b.v+(-2860)*K₀ b.u b.t+(-544)*K₀ b.v b.v+
    (-1414)*K₀ b.v b.t+(-1014)*K₀ b.t b.t+(2409)*X₀ b.r b.r+(2436)*X₀ b.r b.u+
    (582)*X₀ b.r b.v+(60)*X₀ b.r b.t+(633)*X₀ b.u b.u+(300)*X₀ b.u b.v+
    (268)*X₀ b.u b.t+(33)*X₀ b.v b.v+(-296)*X₀ b.v b.t+(-334)*X₀ b.t b.t+
    (-6828)*Y₀ b.r b.r+(-5202)*Y₀ b.r b.u+(-4208)*Y₀ b.r b.v+(-6506)*Y₀ b.r b.t+
    (-961)*Y₀ b.u b.u+(-1678)*Y₀ b.u b.v+(-2532)*Y₀ b.u b.t+(-646)*Y₀ b.v b.v+
    (-1900)*Y₀ b.v b.t+(-1406)*Y₀ b.t b.t := by
  simp only [a5,face,jentry,tableEval,certifya5,fstVal,nxtVal]
  simp only [x5,x5,rawa5,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def rawb5 : G := (((4548,3762,2400,4556),(2074,1645,1060,1989),(856,847,633,1033),(1487,1177,795,1499)),((398,-729,-352,-793),(59,-386,-159,-422),(333,-37,-21,-47),(715,-9,129,107)),((5644,2585,2219,3311),(2328,973,896,1275),(1483,802,667,992),(2393,1096,987,1521)))
lemma certifyb5 : table 5 x5 y5=rawb5 := by decide +kernel

def b5 := face b 5 x5 y5 0 1
lemma evalb5 : b5 b =
    (-4552)*K₀ b.r b.r+(-5840)*K₀ b.r b.u+(-3256)*K₀ b.r b.v+(-6044)*K₀ b.r b.t+
    (-1645)*K₀ b.u b.u+(-1907)*K₀ b.u b.v+(-3166)*K₀ b.u b.t+(-633)*K₀ b.v b.v+
    (-1828)*K₀ b.v b.t+(-1499)*K₀ b.t b.t+(-398)*X₀ b.r b.r+(670)*X₀ b.r b.u+
    (19)*X₀ b.r b.v+(78)*X₀ b.r b.t+(386)*X₀ b.u b.u+(196)*X₀ b.u b.v+
    (431)*X₀ b.u b.t+(21)*X₀ b.v b.v+(-82)*X₀ b.v b.t+(-107)*X₀ b.t b.t+
    (-5644)*Y₀ b.r b.r+(-4913)*Y₀ b.r b.u+(-3702)*Y₀ b.r b.v+(-5704)*Y₀ b.r b.t+
    (-973)*Y₀ b.u b.u+(-1698)*Y₀ b.u b.v+(-2371)*Y₀ b.u b.t+(-667)*Y₀ b.v b.v+
    (-1979)*Y₀ b.v b.t+(-1521)*Y₀ b.t b.t := by
  simp only [b5,face,jentry,tableEval,certifyb5,fstVal,nxtVal]
  simp only [x5,y5,rawb5,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zL5 : Tree 5 := ((((((52,26,4,0),(88,42,24,-1)),((108,56,20,-1),(100,50,36,0))),(((120,58,16,-1),(140,72,44,-1)),((132,66,28,0),(104,50,40,-1)))),((((114,57,10,-1),(152,76,45,0)),((170,83,31,0),(146,73,50,-1))),(((132,68,18,-1),(152,76,46,0)),((130,63,28,0),(89,42,37,-1))))),(((((86,43,9,-1),(130,63,34,0)),((148,76,27,-1),(134,69,47,0))),(((146,73,20,-1),(164,84,53,-1)),((150,75,33,-1),(114,57,44,-1)))),((((104,52,13,0),(134,69,41,0)),((146,73,26,-1),(120,58,43,-1))),(((102,53,15,0),(114,57,36,-1)),((88,42,19,-1),(52,27,23,-1))))))
lemma equalzL5 : tweak false 5 y5=zL5 := by decide +kernel

def rawcL5 : G := (((-364918,-181685,-117947,2139),(-300665,-150168,-92977,1663),(-203875,-101461,-64816,1182),(-377973,-188393,-117330,2126)),((-104855,-52960,5589,397),(30644,15099,24455,-213),(1449,463,14924,-82),(22237,10707,28322,-216)),((-539185,-269651,-123108,2598),(-249907,-125172,-52549,1199),(-221200,-110573,-47857,1041),(-336370,-168285,-71327,1578)))
lemma certifycL5 : table 5 y5 zL5=rawcL5 := by decide +kernel

def cL5 := face b 5 y5 zL5 1 1
lemma evalcL5 : cL5 b =
    (365002)*K₀ b.r b.r+(482392)*K₀ b.r b.u+(321832)*K₀ b.r b.v+(375832)*K₀ b.r b.t+
    (150168)*K₀ b.u b.u+(194438)*K₀ b.u b.v+(186730)*K₀ b.u b.t+(64816)*K₀ b.v b.v+
    (116148)*K₀ b.v b.t+(-2126)*K₀ b.t b.t+(104855)*X₀ b.r b.r+(22316)*X₀ b.r b.u+
    (-7038)*X₀ b.r b.v+(-22634)*X₀ b.r b.t+(-15099)*X₀ b.u b.u+(-24918)*X₀ b.u b.v+
    (-10494)*X₀ b.u b.t+(-14924)*X₀ b.v b.v+(-28240)*X₀ b.v b.t+(216)*X₀ b.t b.t+
    (539185)*Y₀ b.r b.r+(519558)*Y₀ b.r b.u+(344308)*Y₀ b.r b.v+(333772)*Y₀ b.r b.t+
    (125172)*Y₀ b.u b.u+(163122)*Y₀ b.u b.v+(167086)*Y₀ b.u b.t+(47857)*Y₀ b.v b.v+
    (70286)*Y₀ b.v b.t+(-1578)*Y₀ b.t b.t := by
  simp only [cL5,face,jentry,tableEval,certifycL5,fstVal,nxtVal]
  simp only [y5,zL5,rawcL5,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zR5 : Tree 5 := ((((((4,2,24,0),(48,22,20,-1)),((36,20,36,-1),(68,34,16,0))),(((32,14,44,-1),(84,44,28,-1)),((52,26,40,0),(80,38,12,-1)))),((((26,13,42,-1),(88,44,33,0)),((66,31,51,0),(106,53,18,-1))),(((36,20,46,-1),(96,48,26,0)),((58,27,36,0),(73,34,9,-1))))),(((((14,7,37,-1),(74,35,26,0)),((52,28,47,-1),(94,49,19,0))),(((42,21,52,-1),(100,52,33,-1)),((62,31,45,-1),(90,45,12,-1)))),((((24,12,41,0),(78,41,29,0)),((58,29,42,-1),(88,42,15,-1))),(((30,17,35,0),(74,37,20,-1)),((40,18,23,-1),(44,23,3,-1))))))
lemma equalzR5 : tweak true 5 y5=zR5 := by decide +kernel

def rawcR5 : G := (((-235966,-117209,-63455,2139),(-186169,-92920,-56261,1663),(-130075,-64561,-36168,1182),(-234885,-116849,-70362,2126)),((11945,5440,-58119,397),(49284,24419,-9441,-213),(30297,14887,-14508,-82),(57205,28191,-17566,-216)),((-245369,-122743,-145372,2598),(-104787,-52612,-71765,1199),(-95488,-47717,-62201,1041),(-142138,-71169,-96075,1578)))
lemma certifycR5 : table 5 y5 zR5=rawcR5 := by decide +kernel

def cR5 := face b 5 y5 zR5 1 1
lemma evalcR5 : cR5 b =
    (235978)*K₀ b.r b.r+(303384)*K₀ b.r b.u+(193568)*K₀ b.r b.v+(232744)*K₀ b.r b.t+
    (92920)*K₀ b.u b.u+(120822)*K₀ b.u b.v+(115186)*K₀ b.u b.t+(36168)*K₀ b.v b.v+
    (69180)*K₀ b.v b.t+(-2126)*K₀ b.t b.t+(-11945)*X₀ b.r b.r+(-54724)*X₀ b.r b.u+
    (27822)*X₀ b.r b.v+(-57602)*X₀ b.r b.t+(-24419)*X₀ b.u b.u+(-5446)*X₀ b.u b.v+
    (-27978)*X₀ b.u b.t+(14508)*X₀ b.v b.v+(17648)*X₀ b.v b.t+(216)*X₀ b.t b.t+
    (245369)*Y₀ b.r b.r+(227530)*Y₀ b.r b.u+(240860)*Y₀ b.r b.v+(139540)*Y₀ b.r b.t+
    (52612)*Y₀ b.u b.u+(119482)*Y₀ b.u b.v+(69970)*Y₀ b.u b.t+(62201)*Y₀ b.v b.v+
    (95034)*Y₀ b.v b.t+(-1578)*Y₀ b.t b.t := by
  simp only [cR5,face,jentry,tableEval,certifycR5,fstVal,nxtVal]
  simp only [y5,zR5,rawcR5,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def rawa7 : G := (((364250,149447,87482,140520),(149447,61754,35548,57579),(87482,35548,18952,32912),(140520,57579,32912,53268)),((-5251,7270,-5020,-7079),(7270,6551,135,242),(-5020,135,-1880,-2498),(-7079,242,-2498,-4610)),((379098,162488,74452,134012),(162488,69076,32013,57738),(74452,32013,13979,26054),(134012,57738,26054,46684)))
lemma certifya7 : table 7 x7 x7=rawa7 := by decide +kernel

def a7 := face b 7 x7 x7 0 0
lemma evala7 : a7 b =
    (-364246)*K₀ b.r b.r+(-298896)*K₀ b.r b.u+(-174968)*K₀ b.r b.v+(-281040)*K₀ b.r b.t+
    (-61754)*K₀ b.u b.u+(-71096)*K₀ b.u b.v+(-115158)*K₀ b.u b.t+(-18952)*K₀ b.v b.v+
    (-65824)*K₀ b.v b.t+(-53268)*K₀ b.t b.t+(5251)*X₀ b.r b.r+(-14540)*X₀ b.r b.u+
    (10040)*X₀ b.r b.v+(14158)*X₀ b.r b.t+(-6551)*X₀ b.u b.u+(-270)*X₀ b.u b.v+
    (-484)*X₀ b.u b.t+(1880)*X₀ b.v b.v+(4996)*X₀ b.v b.t+(4610)*X₀ b.t b.t+
    (-379098)*Y₀ b.r b.r+(-324976)*Y₀ b.r b.u+(-148904)*Y₀ b.r b.v+(-268024)*Y₀ b.r b.t+
    (-69076)*Y₀ b.u b.u+(-64026)*Y₀ b.u b.v+(-115476)*Y₀ b.u b.t+(-13979)*Y₀ b.v b.v+
    (-52108)*Y₀ b.v b.t+(-46684)*Y₀ b.t b.t := by
  simp only [a7,face,jentry,tableEval,certifya7,fstVal,nxtVal]
  simp only [x7,x7,rawa7,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def rawb7 : G := (((246532,152658,80540,138180),(101330,63353,32812,56874),(55892,33911,18679,32305),(93655,56404,30295,52357)),((9786,10379,-6348,-6118),(11799,7947,-132,832),(-951,1214,-2263,-2503),(224,1507,-2717,-4142)),((277028,162869,69509,137763),(121580,70679,30365,59723),(50817,31323,13466,26456),(97321,55448,24521,47911)))
lemma certifyb7 : table 7 x7 y7=rawb7 := by decide +kernel

def b7 := face b 7 x7 y7 0 1
lemma evalb7 : b7 b =
    (-246536)*K₀ b.r b.r+(-253992)*K₀ b.r b.u+(-136432)*K₀ b.r b.v+(-231836)*K₀ b.r b.t+
    (-63353)*K₀ b.u b.u+(-66723)*K₀ b.u b.v+(-113278)*K₀ b.u b.t+(-18679)*K₀ b.v b.v+
    (-62600)*K₀ b.v b.t+(-52357)*K₀ b.t b.t+(-9786)*X₀ b.r b.r+(-22178)*X₀ b.r b.u+
    (7299)*X₀ b.r b.v+(5894)*X₀ b.r b.t+(-7947)*X₀ b.u b.u+(-1082)*X₀ b.u b.v+
    (-2339)*X₀ b.u b.t+(2263)*X₀ b.v b.v+(5220)*X₀ b.v b.t+(4142)*X₀ b.t b.t+
    (-277028)*Y₀ b.r b.r+(-284449)*Y₀ b.r b.u+(-120326)*Y₀ b.r b.v+(-235084)*Y₀ b.r b.t+
    (-70679)*Y₀ b.u b.u+(-61688)*Y₀ b.u b.v+(-115171)*Y₀ b.u b.t+(-13466)*Y₀ b.v b.v+
    (-50977)*Y₀ b.v b.t+(-47911)*Y₀ b.t b.t := by
  simp only [b7,face,jentry,tableEval,certifyb7,fstVal,nxtVal]
  simp only [x7,y7,rawb7,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zL7 : Tree 7 := ((((((((68,34,4,0),(120,58,32,-1)),((156,80,28,-1),(148,74,52,0))),(((184,90,24,-1),(220,112,68,-1)),((212,106,44,0),(168,82,64,-1)))),((((188,96,20,-1),(260,130,76,0)),((296,146,56,-1),(252,128,92,-1))),(((244,122,36,0),(280,138,88,-1)),((236,120,52,-1),(164,82,68,0))))),(((((184,90,16,-1),(268,136,76,-1)),((324,162,60,0),(296,146,104,-1))),(((316,160,44,-1),(372,186,116,0)),((344,170,72,-1),(252,128,100,-1)))),((((244,122,28,0),(328,162,96,-1)),((348,176,68,-1),(292,146,108,0))),(((264,130,40,-1),(284,144,92,-1)),((228,114,52,0),(152,74,64,-1)))))),((((((162,79,12,0),(248,124,69,0)),((314,157,57,-1),(290,143,100,0))),(((328,162,43,-1),(390,195,119,-1)),((370,185,74,-1),(280,140,109,0)))),((((298,147,31,0),(402,201,114,-1)),((440,218,85,-1),(378,189,137,-1))),(((354,175,52,0),(392,194,123,-1)),((330,163,71,0),(226,111,92,0))))),(((((212,108,18,-1),(312,156,86,0)),((364,184,68,-1),(324,164,114,-1))),(((344,172,46,0),(396,200,124,-1)),((356,180,74,-1),(264,132,102,0)))),((((242,121,26,-1),(312,154,91,-1)),((330,165,65,-1),(274,137,98,-1))),(((228,114,36,0),(248,122,80,-1)),((194,95,44,0),(121,60,51,0))))))),(((((((118,59,9,-1),(194,95,50,0)),((244,124,43,-1),(230,117,79,0))),(((274,137,36,-1),(324,164,101,-1)),((310,155,65,-1),(242,121,92,-1)))),((((260,130,29,0),(358,181,103,0)),((398,199,76,-1),(340,172,123,-1))),(((326,165,47,0),(370,185,116,-1)),((308,156,67,-1),(214,107,89,-1))))),(((((226,111,18,0),(324,164,93,-1)),((390,197,71,0),(354,175,122,0))),(((372,186,51,0),(442,219,137,0)),((402,201,84,-1),(292,148,117,-1)))),((((278,139,33,-1),(370,185,108,-1)),((388,194,77,0),(326,165,119,0))),(((290,143,42,0),(308,154,99,0)),((246,123,57,-1),(162,79,66,0)))))),((((((152,74,11,-1),(230,117,65,0)),((290,143,52,0),(264,132,93,0))),(((294,149,41,0),(350,177,108,0)),((328,164,69,0),(246,123,95,-1)))),((((258,127,28,0),(344,170,99,-1)),((378,187,71,0),(322,159,116,0))),(((296,148,45,0),(326,165,105,0)),((274,137,58,-1),(184,90,75,-1))))),(((((166,85,15,0),(242,121,68,-1)),((276,140,51,-1),(246,123,89,-1))),(((258,127,34,0),(292,148,93,-1)),((262,133,55,0),(194,95,74,0)))),((((168,84,21,0),(214,107,63,-1)),((226,111,44,0),(184,90,67,-1))),(((150,75,25,-1),(162,79,50,0)),((120,58,27,-1),(68,37,33,0))))))))
local instance decTreeSevenL : DecidableEq (Tree 7) := treeDec 7
lemma equalzL7 : tweak false 7 y7=zL7 := by
  decide +kernel

def rawcL7 : G := (((-43640702,-21803933,-14078951,90115),(-26818313,-13399752,-8483823,55238),(-14668479,-7328455,-4593190,30022),(-24725493,-12352566,-7916550,51054)),((-2336159,-1162612,2671551,1066),(-2170772,-1082770,1320954,1905),(991671,496770,1129196,-2888),(935658,469201,1920492,-3801)),((-50932869,-25452189,-11204038,98334),(-29530013,-14757800,-6551926,56593),(-12996982,-6493534,-2759446,24845),(-25380730,-12682939,-5453907,48764)))
lemma certifycL7 : table 7 y7 zL7=rawcL7 := by decide +kernel

def cL7 := face b 7 y7 zL7 1 1
lemma evalcL7 : cL7 b =
    (43640818)*K₀ b.r b.r+(48622304)*K₀ b.r b.u+(28747440)*K₀ b.r b.v+(24635376)*K₀ b.r b.t+
    (13399752)*K₀ b.u b.u+(15812278)*K₀ b.u b.v+(12297328)*K₀ b.u b.t+(4593190)*K₀ b.v b.v+
    (7886528)*K₀ b.v b.t+(-51054)*K₀ b.t b.t+(2336159)*X₀ b.r b.r+(3333384)*X₀ b.r b.u+
    (-3663222)*X₀ b.r b.v+(-936724)*X₀ b.r b.t+(1082770)*X₀ b.u b.u+(-1817724)*X₀ b.u b.v+
    (-471106)*X₀ b.u b.t+(-1129196)*X₀ b.v b.v+(-1917604)*X₀ b.v b.t+(3801)*X₀ b.t b.t+
    (50932869)*Y₀ b.r b.r+(54982202)*Y₀ b.r b.u+(24201020)*Y₀ b.r b.v+(25282396)*Y₀ b.r b.t+
    (14757800)*Y₀ b.u b.u+(13045460)*Y₀ b.u b.v+(12626346)*Y₀ b.u b.t+(2759446)*Y₀ b.v b.v+
    (5429062)*Y₀ b.v b.t+(-48764)*Y₀ b.t b.t := by
  simp only [cL7,face,jentry,tableEval,certifycL7,fstVal,nxtVal]
  simp only [y7,zL7,rawcL7,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
set_option maxHeartbeats 12000000

variable (b : Base n)

def zR7 : Tree 7 := ((((((((4,2,32,0),(64,30,28,-1)),((52,28,52,-1),(100,50,24,0))),(((48,22,68,-1),(132,68,44,-1)),((84,42,64,0),(128,62,20,-1)))),((((36,20,76,-1),(148,74,56,0)),((112,54,92,-1),(180,92,36,-1))),(((68,34,88,0),(176,86,52,-1)),((100,52,68,-1),(132,66,16,0))))),(((((32,14,76,-1),(148,76,60,-1)),((116,58,104,0),(208,102,44,-1))),(((84,44,116,-1),(228,114,72,0)),((144,70,100,-1),(196,100,28,-1)))),((((52,26,96,0),(192,94,68,-1)),((132,68,108,-1),(212,106,40,0))),(((80,38,92,-1),(180,92,52,-1)),((100,50,64,0),(128,62,12,-1)))))),((((((26,11,68,0),(136,68,57,0)),((114,57,101,-1),(202,99,44,0))),(((88,42,119,-1),(238,119,75,-1)),((154,77,106,-1),(216,108,33,0)))),((((66,31,115,0),(234,117,82,-1)),((168,82,137,-1),(274,137,53,-1))),(((106,51,124,0),(248,122,71,-1)),((146,71,91,0),(186,91,20,0))))),(((((36,20,86,-1),(176,88,66,0)),((132,68,116,-1),(228,116,46,-1))),(((96,48,122,0),(244,124,76,-1)),((148,76,102,-1),(208,104,26,0)))),((((58,29,90,-1),(184,90,63,-1)),((130,65,101,-1),(202,101,34,-1))),(((68,34,80,0),(160,78,44,-1)),((90,43,52,0),(105,52,7,0))))))),(((((((14,7,53,-1),(106,51,42,0)),((84,44,79,-1),(158,81,35,0))),(((74,37,100,-1),(196,100,65,-1)),((126,63,93,-1),(186,93,28,-1)))),((((52,26,105,0),(206,105,75,0)),((150,75,124,-1),(244,124,47,-1))),(((94,49,115,0),(234,117,68,-1)),((132,68,87,-1),(174,87,21,-1))))),(((((42,19,90,0),(180,92,73,-1)),((142,73,123,0),(250,123,50,0))),(((100,50,135,0),(274,135,85,0)),((170,85,116,-1),(228,116,33,-1)))),((((62,31,109,-1),(218,109,76,-1)),((148,74,121,0),(238,121,43,0))),(((90,43,98,0),(196,98,55,0)),((110,55,69,-1),(138,67,10,0)))))),((((((24,10,63,-1),(126,65,53,0)),((106,51,92,0),(184,92,41,0))),(((78,41,109,0),(214,109,68,0)),((136,68,97,0),(190,95,27,-1)))),((((58,27,100,0),(200,98,71,-1)),((146,71,115,0),(234,115,44,0))),(((88,44,105,0),(206,105,61,0)),((122,61,74,-1),(152,74,15,-1))))),(((((30,17,67,0),(138,69,52,-1)),((100,52,87,-1),(174,87,37,-1))),(((74,35,90,0),(180,92,57,-1)),((110,57,75,0),(154,75,18,0)))),((((40,20,65,0),(126,63,43,-1)),((90,43,68,0),(136,66,23,-1))),(((46,23,53,-1),(106,51,26,0)),((56,26,31,-1),(60,33,5,0))))))))
local instance decTreeSevenR : DecidableEq (Tree 7) := treeDec 7
lemma equalzR7 : tweak true 7 y7=zR7 := by
  decide +kernel

def rawcR7 : G := (((-28104198,-14035681,-7714987,90115),(-16935945,-8458568,-4908767,55238),(-9168623,-4578527,-2732174,30022),(-15803029,-7891334,-4431210,51054)),((5363585,2687260,-3851649,1066),(2655748,1330490,-2413214,1905),(2261607,1131738,-637464,-2888),(3847826,1925285,-1458972,-3801)),((-22308277,-11139893,-14263166,98334),(-13049621,-6517604,-8210674,56593),(-5494446,-2742266,-3738926,24845),(-10859170,-5422159,-7235935,48764)))
lemma certifycR7 : table 7 y7 zR7=rawcR7 := by decide +kernel

def cR7 := face b 7 y7 zR7 1 1
lemma evalcR7 : cR7 b =
    (28104210)*K₀ b.r b.r+(30971632)*K₀ b.r b.u+(16883664)*K₀ b.r b.v+(15712912)*K₀ b.r b.t+
    (8458568)*K₀ b.u b.u+(9487294)*K₀ b.u b.v+(7836096)*K₀ b.u b.t+(2732174)*K₀ b.v b.v+
    (4401188)*K₀ b.v b.t+(-51054)*K₀ b.t b.t+(-5363585)*X₀ b.r b.r+(-5343008)*X₀ b.r b.u+
    (1590042)*X₀ b.r b.v+(-3848892)*X₀ b.r b.t+(-1330490)*X₀ b.u b.u+(1281476)*X₀ b.u b.v+
    (-1927190)*X₀ b.u b.t+(637464)*X₀ b.v b.v+(1461860)*X₀ b.v b.t+(3801)*X₀ b.t b.t+
    (22308277)*Y₀ b.r b.r+(24189514)*Y₀ b.r b.u+(19757612)*Y₀ b.r b.v+(10760836)*Y₀ b.r b.t+
    (6517604)*Y₀ b.u b.u+(10952940)*Y₀ b.u b.v+(5365566)*Y₀ b.u b.t+(3738926)*Y₀ b.v b.v+
    (7211090)*Y₀ b.v b.t+(-48764)*Y₀ b.t b.t := by
  simp only [cR7,face,jentry,tableEval,certifycR7,fstVal,nxtVal]
  simp only [y7,zR7,rawcR7,readG,readM,dot,Base.gram,Base.mat,Base.rect,next,first,
    DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  ring

end Scheme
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
def cc (α : Bool) (i : ℕ) (y : Tree i) := face b i y (tweak α i y) 1 1
lemma moveL3 : cc b false 3 y3=cL3 b := by
  unfold cc
  rw [equalzL3]
  rfl
lemma moveL5 : cc b false 5 y5=cL5 b := by
  unfold cc
  rw [equalzL5]
  rfl
lemma moveL7 : cc b false 7 y7=cL7 b := by
  unfold cc
  rw [equalzL7]
  rfl
lemma moveR3 : cc b true 3 y3=cR3 b := by
  unfold cc
  rw [equalzR3]
  rfl
lemma moveR5 : cc b true 5 y5=cR5 b := by
  unfold cc
  rw [equalzR5]
  rfl
lemma moveR7 : cc b true 7 y7=cR7 b := by
  unfold cc
  rw [equalzR7]
  rfl
lemma addBack {x y m : ℤ} (h : m ∣ y) (g : m ∣ x-y) : m ∣ x := by
  simpa using dvd_add g h

set_option maxHeartbeats 2200000
lemma jump (α : Bool) (h : Law b) (g : Bits b) (ht : (64:ℤ) ∣ K₀ b.u b.t)
    (hv : (64:ℤ) ∣ K₀ b.v b.t) (hs : (64:ℤ) ∣ K₀ b.t b.t)
    (sa : (64:ℤ) ∣ sumA b) (sc : (128:ℤ) ∣ (if α then sumR b else sumL b)) :
    (4:ℤ) ∣ a3 b ∧ (8:ℤ) ∣ b3 b ∧ (8:ℤ) ∣ cc b α 3 y3 ∧
    (16:ℤ) ∣ a5 b-a3 b ∧ (16:ℤ) ∣ b5 b-b3 b ∧ (16:ℤ) ∣ cc b α 5 y5-cc b α 3 y3 ∧
    (64:ℤ) ∣ a7 b-2*a5 b+a3 b ∧ (32:ℤ) ∣ b7 b-2*b5 b+b3 b ∧
    (128:ℤ) ∣ cc b α 7 y7-2*cc b α 5 y5+cc b α 3 y3 := by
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
  clear lo hi k13 k23 k33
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
  have bd : (4:ℤ) ∣ a3 b ∧ (8:ℤ) ∣ b3 b ∧ (16:ℤ) ∣ a5 b-a3 b ∧ (16:ℤ) ∣ b5 b-b3 b ∧
      (64:ℤ) ∣ a7 b-2*a5 b+a3 b ∧ (32:ℤ) ∣ b7 b-2*b5 b+b3 b := by
    rw [evala3,evalb3,evala5,evalb5,evala7,evalb7]
    unfold sumA at sa
    refine ⟨?_,?_,addBack t ?_,addBack p ?_,addBack sa ?_,?_⟩
    all_goals
      clear sa sc p t
      simp only [har0,har1,har2,har3,hdr0,hdr1,hdr2,
      hdr3,hk00,hk01,hk02,hk11,hk12,hht,
      hk22,hhv,hhs,ha11,ha12,ha13,ha22,
      ha23,ha33,hd11,hd12,hd13,hd22,hd23,
      hd33,k03]
      clear har0 har1 har2 har3 hdr0 hdr1 hdr2 hdr3 hk00 hk01 hk02 hk11 hk12 hht hk22 hhv hhs ha11 ha12 ha13 ha22 ha23 ha33 hd11 hd12 hd13 hd22 hd23 hd33 k03
      omega
  have rem : (8:ℤ) ∣ cc b α 3 y3 ∧ (16:ℤ) ∣ cc b α 5 y5-cc b α 3 y3 ∧
      (128:ℤ) ∣ cc b α 7 y7-2*cc b α 5 y5+cc b α 3 y3 := by
    cases α
    · change (128:ℤ) ∣ sumL b at sc
      unfold sumL at sc
      rw [moveL3,moveL5,moveL7,evalcL3,evalcL5,evalcL7]
      refine ⟨?_,addBack p ?_,addBack sc ?_⟩
      all_goals
        clear sa sc p t bd
        simp only [har0,har1,har2,har3,hdr0,hdr1,hdr2,
          hdr3,hk00,hk01,hk02,hk11,hk12,hht,
          hk22,hhv,hhs,ha11,ha12,ha13,ha22,
          ha23,ha33,hd11,hd12,hd13,hd22,hd23,
          hd33,k03]
        clear har0 har1 har2 har3 hdr0 hdr1 hdr2 hdr3 hk00 hk01 hk02 hk11 hk12 hht hk22 hhv hhs ha11 ha12 ha13 ha22 ha23 ha33 hd11 hd12 hd13 hd22 hd23 hd33 k03
        omega
    · change (128:ℤ) ∣ sumR b at sc
      unfold sumR at sc
      rw [moveR3,moveR5,moveR7,evalcR3,evalcR5,evalcR7]
      refine ⟨?_,addBack p ?_,addBack sc ?_⟩
      all_goals
        clear sa sc p t bd
        simp only [har0,har1,har2,har3,hdr0,hdr1,hdr2,
          hdr3,hk00,hk01,hk02,hk11,hk12,hht,
          hk22,hhv,hhs,ha11,ha12,ha13,ha22,
          ha23,ha33,hd11,hd12,hd13,hd22,hd23,
          hd33,k03]
        clear har0 har1 har2 har3 hdr0 hdr1 hdr2 hdr3 hk00 hk01 hk02 hk11 hk12 hht hk22 hhv hhs ha11 ha12 ha13 ha22 ha23 ha33 hd11 hd12 hd13 hd22 hd23 hd33 k03
        omega
  obtain ⟨i1,i2,i3,i4,i5,i6⟩:=bd
  exact ⟨i1,i2,rem.1,i3,i4,rem.2.1,i5,i6,rem.2.2⟩

lemma jumpProd {x y z p q r a b c : ℤ}
    (hx : (4:ℤ) ∣ x) (hp : (8:ℤ) ∣ p) (ha : (8:ℤ) ∣ a)
    (hy : (16:ℤ) ∣ y-x) (hq : (16:ℤ) ∣ q-p) (hb : (16:ℤ) ∣ b-a)
    (hz : (64:ℤ) ∣ z-2*y+x) (hr : (32:ℤ) ∣ r-2*q+p) (hc : (128:ℤ) ∣ c-2*b+a) :
    (512:ℤ) ∣ (z*c-r^2)-2*(y*b-q^2)+(x*a-p^2) := by
  obtain ⟨X,Xh⟩:=hx
  obtain ⟨P,Ph⟩:=hp
  obtain ⟨A,Ah⟩:=ha
  obtain ⟨Y,Yh⟩:=hy
  obtain ⟨Q,Qh⟩:=hq
  obtain ⟨B,Bh⟩:=hb
  obtain ⟨Z,Zh⟩:=hz
  obtain ⟨R,Rh⟩:=hr
  obtain ⟨C,Ch⟩:=hc
  rw [show z=64*Z+2*y-x by omega,show r=32*R+2*q-p by omega,show c=128*C+2*b-a by omega,
      show y=16*Y+x by omega,show q=16*Q+p by omega,show b=16*B+a by omega,Xh,Ph,Ah]
  ring_nf
  omega

end Scheme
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
set_option maxHeartbeats 12000000
variable {L : ℤ}
lemma minorErr9 {a b c x y z : ℤ} (ha : (4:ℤ) ∣ a) (hb : (8:ℤ) ∣ b) (hc : (8:ℤ) ∣ c)
    (ex : (64:ℤ) ∣ x-a) (ey : (64:ℤ) ∣ y-b) (ez : (128:ℤ) ∣ z-c) :
    (512:ℤ) ∣ (x*z-y^2)-(a*c-b^2) := by
  have gx : (4:ℤ) ∣ x := by omega
  have gy : (8:ℤ) ∣ y+b := by omega
  rw [show x*z-y^2-(a*c-b^2)=x*(z-c)+(x-a)*c-(y-b)*(y+b) by ring]
  exact dvd_sub (dvd_add (mul_dvd_mul gx ez) (mul_dvd_mul ex hc)) (mul_dvd_mul ey gy)
lemma rawNine (m : ℕ) (h : n=m+2) (x y w : Z n) (hw : tw w) (hx : good x L 0) (hy : good y L 1)
    (hn : n%4=0)
    (ha : (4:ℤ) ∣ jentry L x x 0 0) (hb : (8:ℤ) ∣ jentry L x y 0 1) (hz : (8:ℤ) ∣ jentry L y (y+(4:ℤ) • w) 1 1) :
    (512:ℤ) ∣ L^4*gap m-(full n).det*(jentry L x x 0 0*jentry L y (y+(4:ℤ) • w) 1 1-jentry L x y 0 1^2) := by
  subst n
  let i : Fin (m+2):=⟨0,by omega⟩
  let j : Fin (m+2):=⟨1,by omega⟩
  have ho:=oddD hn
  have eq:=adjugate_two_corner_principal_minor m (full (m+2))
    (fun h=>ho (h ▸ dvd_zero _))
  have e : (full (m+2)).submatrix (fun a : Fin m=>a.succ.succ) (fun a : Fin m=>a.succ.succ) =
      hankel b 4 m := by
    ext k l
    simp only [submatrix_apply,full,hankel,Fin.val_succ]
    rw [show k.val+1+1+(l.val+1+1)+0=k.val+l.val+4 by omega]
  rw [e] at eq
  let D:=(full (m+2)).det
  let C:=(full (m+2)).adjugate
  have E : C i i*C j j-C i j^2=D*gap m := by
    have g:C j i=C i j := (isSym _).adjugate.apply i j
    change C i i*C j j-C i j*C j i=D*gap m at eq
    rw [g] at eq
    rwa [sq]
  have A:=near64 i i x x hx hx ho
  have B:=near64 i j x y hx hy ho
  have Z:=near128 j y w hy hw ho
  have eA : joint L x x i i=jentry L x x 0 0 := by simp [joint,jentry,atN,i];ring
  have eB : joint L x y i j=jentry L x y 0 1 := by simp [joint,jentry,atN,i,j];ring
  have eZ : joint L y (y+(4:ℤ) • w) j j=jentry L y (y+(4:ℤ) • w) 1 1 := by simp [joint,jentry,atN,j];ring
  rw [eA] at A
  rw [eB] at B
  rw [eZ] at Z
  have H:=minorErr9 (dvd_mul_of_dvd_right ha D) (dvd_mul_of_dvd_right hb D)
    (dvd_mul_of_dvd_right hz D) (dvd_sub_comm.mp A) (dvd_sub_comm.mp B) (dvd_sub_comm.mp Z)
  apply cancel ho 9
  change (512:ℤ) ∣ D*(L^4*gap m-D*(jentry L x x 0 0*jentry L y (y+(4:ℤ) • w) 1 1-jentry L x y 0 1^2))
  rw [show D*(L^4*gap m-D*(jentry L x x 0 0*jentry L y (y+(4:ℤ) • w) 1 1-jentry L x y 0 1^2))=
      (L^2*C i i*(L^2*C j j)-(L^2*C i j)^2)-(D*jentry L x x 0 0*(D*jentry L y (y+(4:ℤ) • w) 1 1)-(D*jentry L x y 0 1)^2)
      by linear_combination -L^4*E]
  exact H


def normGap (n : ℕ) : ZMod 512 :=
  ((gap (n-2) : ℤ):ZMod 512)*Ring.inverse (((full n).det:ℤ):ZMod 512)
lemma unit9 {D : ℤ} (ho : ¬ 2 ∣ D) : IsUnit (D:ZMod 512) := by
    have c : IsCoprime D (512:ℤ) := by
      have u:=((Int.prime_two.coprime_iff_not_dvd.mpr ho).symm.pow_right (n:=9))
      exact u
    obtain ⟨a,b,e⟩:=c
    have f:=congrArg (fun t : ℤ=>(t:ZMod 512)) e
    push_cast at f
    have v : (512:ZMod 512)=0:=by decide
    rw [v,mul_zero,add_zero] at f
    exact ⟨⟨_,(a:ZMod 512),by rw [mul_comm];exact f,f⟩,rfl⟩
lemma castGap (g : ℤ) {n : ℕ} (_hn : 2 ≤ n) (ho : ¬2 ∣ (full n).det)
    (h : (512:ℤ) ∣ L^4*gap (n-2)-(full n).det*g) :
    (L:ZMod 512)^4 * normGap n = g := by
  let D:=(full n).det
  have h1 : IsUnit (D:ZMod 512):=unit9 ho
  have e0: ((L^4*gap (n-2)-(full n).det*g:ℤ):ZMod 512)=0 :=
    (CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr h
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_pow] at e0
  rw [normGap,←mul_assoc,sub_eq_zero.mp e0,mul_comm (D:ZMod 512) (g:ZMod 512),
    mul_assoc,Ring.mul_inverse_cancel _ h1,mul_one]

lemma consNine {d : Frame n} (l : Lift d) (i : ℕ) (hn : 2 ≤ size n i) (h4 : size n i%4=0)
    (x y : Tree i) (sx : solve i x 1 0=true) (sy : solve i y 0 1=true)
    (ha : (4:ℤ) ∣ face l.base i x x 0 0) (hb : (8:ℤ) ∣ face l.base i x y 0 1)
    (hc : (8:ℤ) ∣ cc l.base d.α i y) :
    (l.base.L:ZMod 512)^4 * normGap (size n i) =
      ((face l.base i x x 0 0*cc l.base d.α i y - face l.base i x y 0 1^2:ℤ):ZMod 512) := by
  have hx : good (pack l.base i x) l.base.L 0:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sx z
  have hy : good (pack l.base i y) l.base.L 1:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid l.law _ _ _ _ sy z
  apply castGap _ hn (oddD h4)
  simp only [cc,face,packT] at hc ⊢
  exact rawNine _ (by omega) _ _ _ (chiOk l i) hx hy h4 ha hb hc

end Scheme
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
set_option maxHeartbeats 12000000
lemma doneNine (m : ℕ) :
    normGap (16*(64*(m+1)))-2*normGap (4*(64*(m+1)))+normGap (64*(m+1))=0 := by
  obtain ⟨d,hd⟩:=alignedFrame m
  obtain ⟨l⟩:=lifted d hd
  let b:=l.base
  obtain ⟨ht,hv,hs⟩:=l.kExtra
  obtain ⟨sa,sc⟩:=l.sumD
  obtain ⟨hx,hp,ha,hy,hq,hb,hz,hr,hc⟩:=jump b d.α l.law (l.gram l.low l.high) ht hv hs sa sc
  have j:=jumpProd hx hp ha hy hq hb hz hr hc
  have y : (4:ℤ) ∣ a5 b:=by omega
  have z : (4:ℤ) ∣ a7 b:=by omega
  have q : (8:ℤ) ∣ b5 b:=by omega
  have r : (8:ℤ) ∣ b7 b:=by omega
  have u : (8:ℤ) ∣ cc b d.α 5 y5:=by omega
  have v : (8:ℤ) ∣ cc b d.α 7 y7:=by omega
  have f:=consNine l 3 (by simp only [size];omega) (by simp only [size];omega) x3 y3 validx3 validy3 hx hp ha
  have g:=consNine l 5 (by simp only [size];omega) (by simp only [size];omega) x5 y5 validx5 validy5 y q u
  have h:=consNine l 7 (by simp only [size];omega) (by simp only [size];omega) x7 y7 validx7 validy7 z r v
  rw [show size (8*m+8) 3=64*(m+1) by simp only [size];ring] at f
  rw [show size (8*m+8) 5=4*(64*(m+1)) by simp only [size];ring] at g
  rw [show size (8*m+8) 7=16*(64*(m+1)) by simp only [size];ring] at h
  apply ((unit9 (D:=l.base.L) d.odd).pow 4).mul_right_inj.mp
  rw [mul_zero,mul_add,mul_sub,mul_left_comm _ (2:ZMod 512),f,g,h]
  have t:=(CharP.intCast_eq_zero_iff (ZMod 512) 512 _).mpr j
  push_cast at t ⊢
  exact t
lemma interpret (n : ℕ) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod 512)
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    H 4 (n-2)*Ring.inverse (H 0 n)=normGap n := by
  intro z H
  have h (j k : ℕ) : H j k = ((hankel b j k).det:ZMod 512) := by
    change _=(Int.castRingHom (ZMod 512)) (hankel b j k).det
    rw [RingHom.map_det]
    congr 1
  rw [h,h]
  rfl
end Scheme
end
end DiatomicCube

theorem stern_diatomic_filtered_step_two_curvature (m : ℕ) :
    let b:=fun j : ℕ=> (((sternDiatomic j+sternDiatomic (j+1)+sternDiatomic (j+2))/2 : ℕ):ZMod 512)
    let H:=fun h n : ℕ => (Matrix.of (fun i j : Fin n => b (i.val+j.val+h))).det
    let R:=fun n : ℕ => H 4 (n-2)*Ring.inverse (H 0 n)
    let n:=64*(m+1)
    R (16*n) - 2*R (4*n) + R n = 0 := by
  intro b H R n
  have h (t : ℕ) : R t=DiatomicCube.Scheme.normGap t:=DiatomicCube.Scheme.interpret t
  rw [h,h,h]
  exact DiatomicCube.Scheme.doneNine m
