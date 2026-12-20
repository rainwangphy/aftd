import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# stern_diatomic_corner_responses

Topic: elementary_number_theory   Node: 4785fe9e12e0

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

Given a frame at order n, the explicit second columns at orders 2n and 4n solve against the prescribed odd multiple of the second coordinate modulo four. Their characteristic-corrected quadratic expressions modulo 32 are respectively 16−u−v and −2t−3u−v, where t,u,v are the quadratic values of the original column for the half-filter and the ordinary shifts zero and one.
-/

namespace DiatomicRay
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

lemma z0 (hn : 0 < n) (f g : Z n) : atN (zip f g) 0=atN f 0 := by
  rw [atN,dif_pos (by omega),atN,dif_pos hn]
  change zip f g (DiatomicBlocks.perm n (.inl ⟨0,hn⟩))=_
  simp [zip]
lemma z1 (hn : 0 < n) (f g : Z n) : atN (zip f g) 1=atN g 0 := by
  rw [atN,dif_pos (by omega),atN,dif_pos hn]
  change zip f g (DiatomicBlocks.perm n (.inr ⟨0,hn⟩))=_
  simp [zip]
lemma getAdd (f g : Z n) (i : ℕ) : atN (f+g) i=atN f i+atN g i := by
  unfold atN;split <;> simp
lemma getMul (f : Z n) (a : ℤ) (i : ℕ) : atN (a • f) i=a*atN f i := by
  unfold atN;split <;> simp
lemma getZero (i : ℕ) : atN (0 : Z n) i=0 := by simp [atN]
lemma unzip (x : Z (2*n)) : ∃ a b : Z n,x=zip a b := by
  let e:=DiatomicBlocks.perm n
  refine ⟨fun i=>x (e (.inl i)),fun i=>x (e (.inr i)),?_⟩
  funext i
  obtain ⟨j,rfl⟩:=e.surjective i
  cases j <;> simp [zip,e]

lemma kz (a b c d : Z n) :
    K₀ (zip a b) (zip c d)=X₀ a c+Y₀ a c+(K₀ a d+Y₀ a d)+
    (K₀ b c+Y₀ b c+(K₀ b d+K₀ b d-X₀ b d)) := (blocks 0 a b c d).2.2
lemma xz (a b c d : Z n) :
    X₀ (zip a b) (zip c d)=X₀ a c+(X₀ a d+Y₀ a d)+(X₀ b c+Y₀ b c+Y₀ b d) :=
  (blocks 0 a b c d).1
lemma yz (a b c d : Z n) :
    Y₀ (zip a b) (zip c d)=X₀ a c+Y₀ a c+Y₀ a d+
      (Y₀ b c+(K₀ b d+K₀ b d-X₀ b d)) := (blocks 0 a b c d).2.1

lemma splitEv (x y : Z n) (a : ℕ) :
    ev s (zip x y) (2*a)=ev s x a+(ev s y a+ev s y (a+1)) ∧
    ev s (zip x y) (2*a+1)=ev s x a+ev s x (a+1)+ev s y (a+1) := by
  have f (i : Fin n) : (DiatomicBlocks.perm n (.inl i)).val=2*i.val := rfl
  have g (i : Fin n) : (DiatomicBlocks.perm n (.inr i)).val=2*i.val+1 := rfl
  have h (k : ℕ) : ev s (zip x y) k=(∑ i : Fin n,s (2*i.val+k)*x i)+
      ∑ i : Fin n,s (2*i.val+1+k)*y i := by
    rw [ev,←(DiatomicBlocks.perm n).sum_comp,Fintype.sum_sum_type]
    simp only [f,g,zip,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
  have evn (i : ℕ) : s (2*i+2*a)=s (i+a) := by rw [s,←mul_add,DiatomicLift.even]
  have od (i : ℕ) : s (2*i+1+2*a)=s (i+a)+s (i+(a+1)) := by
    rw [s,show 2*i+1+2*a=2*(i+a)+1 by omega,DiatomicLift.odd,Nat.add_assoc]
  have od' (i : ℕ) : s (2*i+(2*a+1))=s (i+a)+s (i+(a+1)) := by
    rw [show 2*i+(2*a+1)=2*i+1+2*a by omega,od]
  have e' (i : ℕ) : s (2*i+1+(2*a+1))=s (i+(a+1)) := by
    rw [s,show 2*i+1+(2*a+1)=2*(i+(a+1)) by omega,DiatomicLift.even]
  rw [h,h]
  simp only [evn,od,od',e',add_mul,Finset.sum_add_distrib,ev,and_self]

def approx (x : Z n) (L : ℤ) (i : ℕ) := ∀ z, (4:ℤ) ∣ K₀ x z-L*atN z i
def char (w : Z n) := ∀ z, (2:ℤ) ∣ K₀ z z-K₀ w z
namespace Frame
variable (d : Frame n)
def x := zip ((-2:ℤ) • d.r+(2:ℤ) • d.U) (d.r+(2:ℤ) • d.V)
def y := zip (d.r+(2:ℤ) • d.V) ((2:ℤ) • (d.U+d.V))
def c := zip (d.f 2) (d.f 3)
def xx4 := zip (zip ((4:ℤ) • d.r+(2:ℤ) • d.V) ((-2:ℤ) • d.r+(2:ℤ) • (d.U+d.V)))
    (zip 0 d.r)
def yy4 := zip (zip 0 d.r) (zip ((-2:ℤ) • d.r+(2:ℤ) • (d.U+d.V)) ((2:ℤ) • d.U))
def cc4 := zip (zip (d.f 2+d.f 3) (d.f 2)) (zip (d.f 3) (d.f 2+d.f 3))
lemma sz (d : Frame n) : 0<2*n := by have:=d.hn;omega

lemma mute (z : Z n) :
    (2:ℤ) ∣ X₀ d.U z ∧ (2:ℤ) ∣ X₀ d.V z ∧ (2:ℤ) ∣ Y₀ d.U z ∧ (2:ℤ) ∣ Y₀ d.V z := by
  have a:=d.sx 1 (by decide) z
  have b:=d.sx 2 (by decide) z
  have c:=d.sx 3 (by decide) z
  have e:=d.sy 1 (by decide) z
  have f:=d.sy 2 (by decide) z
  have g:=d.sy 3 (by decide) z
  cases t:d.α <;> simp only [U,V,t,Bool.false_eq_true,if_true,if_false,left] <;> omega

lemma ch2 : char d.c := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  have l:=par (zip a b)
  rw [(splitEv a b 1).1] at l
  have g:=ev2 b 0
  have x:=d.q a
  have y:=d.p b
  have t:=d.sx 2 (by decide) a
  have u:=d.sy 2 (by decide) a
  have v:=d.sy 2 (by decide) b
  have w:=d.sy 3 (by decide) a
  have h:=d.sx 3 le_rfl b
  rw [c,kz (d.f 2)]
  norm_num only [Nat.reduceAdd] at g l
  omega

lemma ch4 : char d.cc4 := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  obtain ⟨a₀,a₁,rfl⟩:=unzip a
  obtain ⟨b₀,b₁,rfl⟩:=unzip b
  have l:=par (zip (zip a₀ a₁) (zip b₀ b₁))
  rw [(splitEv _ _ 1).1,(splitEv _ _ 0).2,(splitEv _ _ 0).2,(splitEv _ _ 1).1] at l
  have h:=ev2 b₁ 0
  have hpa₀:=d.p a₀
  have hqa₀:=d.q a₀
  have hsx2a₀:=d.sx 2 (by decide) a₀
  have hsx3a₀:=d.sx 3 (by decide) a₀
  have hsy2a₀:=d.sy 2 (by decide) a₀
  have hsy3a₀:=d.sy 3 (by decide) a₀
  have hpa₁:=d.p a₁
  have hqa₁:=d.q a₁
  have hsx2a₁:=d.sx 2 (by decide) a₁
  have hsx3a₁:=d.sx 3 (by decide) a₁
  have hsy2a₁:=d.sy 2 (by decide) a₁
  have hsy3a₁:=d.sy 3 (by decide) a₁
  have hpb₀:=d.p b₀
  have hqb₀:=d.q b₀
  have hsx2b₀:=d.sx 2 (by decide) b₀
  have hsx3b₀:=d.sx 3 (by decide) b₀
  have hsy2b₀:=d.sy 2 (by decide) b₀
  have hsy3b₀:=d.sy 3 (by decide) b₀
  have hpb₁:=d.p b₁
  have hqb₁:=d.q b₁
  have hsx2b₁:=d.sx 2 (by decide) b₁
  have hsx3b₁:=d.sx 3 (by decide) b₁
  have hsy2b₁:=d.sy 2 (by decide) b₁
  have hsy3b₁:=d.sy 3 (by decide) b₁
  generalize K₀ (zip (zip a₀ a₁) (zip b₀ b₁)) (zip (zip a₀ a₁) (zip b₀ b₁))=R at l ⊢
  simp only [cc4,kz,xz,yz,left]
  norm_num only [Nat.reduceAdd] at l h
  omega

lemma apx : approx d.x d.L 0 := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  obtain ⟨xa,ya⟩:=d.responses a
  obtain ⟨ua,va,wa,ta⟩:=d.mute a
  have ka:=d.kr a
  obtain ⟨xb,yb⟩:=d.responses b
  obtain ⟨ub,vb,wb,tb⟩:=d.mute b
  have kb:=d.kr b
  simp only [x,kz,xz,yz,left,ls,zl,z0 d.sz,z0 d.hn,z0 d.hn]
  omega

lemma apy : approx d.y d.L 1 := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  obtain ⟨xa,ya⟩:=d.responses a
  obtain ⟨ua,va,wa,ta⟩:=d.mute a
  have ka:=d.kr a
  obtain ⟨xb,yb⟩:=d.responses b
  obtain ⟨ub,vb,wb,tb⟩:=d.mute b
  have kb:=d.kr b
  simp only [y,kz,xz,yz,left,ls,zl,z1 d.sz,z1 d.hn,z0 d.hn]
  omega

lemma apxx4 : approx d.xx4 d.L 0 := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  obtain ⟨a₀,a₁,rfl⟩:=unzip a
  obtain ⟨b₀,b₁,rfl⟩:=unzip b
  obtain ⟨xa₀,ya₀⟩:=d.responses a₀
  obtain ⟨ua₀,va₀,wa₀,ta₀⟩:=d.mute a₀
  have ka₀:=d.kr a₀
  obtain ⟨xa₁,ya₁⟩:=d.responses a₁
  obtain ⟨ua₁,va₁,wa₁,ta₁⟩:=d.mute a₁
  have ka₁:=d.kr a₁
  obtain ⟨xb₀,yb₀⟩:=d.responses b₀
  obtain ⟨ub₀,vb₀,wb₀,tb₀⟩:=d.mute b₀
  have kb₀:=d.kr b₀
  obtain ⟨xb₁,yb₁⟩:=d.responses b₁
  obtain ⟨ub₁,vb₁,wb₁,tb₁⟩:=d.mute b₁
  have kb₁:=d.kr b₁
  simp only [xx4,kz,xz,yz,left,ls,zl,z0 d.sz,z0 d.hn,z0 d.hn]
  omega

lemma apyy4 : approx d.yy4 d.L 1 := by
  intro z
  obtain ⟨a,b,rfl⟩:=unzip z
  obtain ⟨a₀,a₁,rfl⟩:=unzip a
  obtain ⟨b₀,b₁,rfl⟩:=unzip b
  obtain ⟨xa₀,ya₀⟩:=d.responses a₀
  obtain ⟨ua₀,va₀,wa₀,ta₀⟩:=d.mute a₀
  have ka₀:=d.kr a₀
  obtain ⟨xa₁,ya₁⟩:=d.responses a₁
  obtain ⟨ua₁,va₁,wa₁,ta₁⟩:=d.mute a₁
  have ka₁:=d.kr a₁
  obtain ⟨xb₀,yb₀⟩:=d.responses b₀
  obtain ⟨ub₀,vb₀,wb₀,tb₀⟩:=d.mute b₀
  have kb₀:=d.kr b₀
  obtain ⟨xb₁,yb₁⟩:=d.responses b₁
  obtain ⟨ub₁,vb₁,wb₁,tb₁⟩:=d.mute b₁
  have kb₁:=d.kr b₁
  simp only [yy4,kz,xz,yz,left,ls,zl,z1 d.sz,z1 d.hn,z0 d.hn]
  omega

lemma atx : atN d.x 0=(-2)*atN d.r 0 ∧ atN d.x 1=atN d.r 0 ∧
    atN d.y 0=atN d.r 0 ∧ atN d.y 1=0 ∧ atN d.c 1=0 ∧
    atN d.xx4 0=4*atN d.r 0 ∧ atN d.xx4 1=0 ∧ atN d.yy4 0=0 ∧
    atN d.yy4 1=(-2)*atN d.r 0 ∧ atN d.cc4 1=0 := by
  have f:=d.f0 1 le_rfl (by decide)
  have g:=d.f0 2 (by decide) (by decide)
  have h:=d.f0 3 (by decide) (by decide)
  cases t:d.α <;> simp only [Bool.false_eq_true,if_true,if_false,x,y,c,xx4,yy4,cc4,z0 d.sz,z1 d.sz,z0 d.hn,z1 d.hn,U,V,t,
    getAdd,getMul,getZero,f,g,h,zero_add,add_zero,mul_zero,and_self]

end Frame
end
end DiatomicRay

namespace DiatomicRay
open DiatomicRep Matrix LUMoment
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 4500000
set_option maxRecDepth 4200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

def fst (L : ℤ) (x : Z n) := 2*L*atN x 0-K₀ x x
def off (L : ℤ) (x y : Z n) := L*(atN x 1+atN y 0)-K₀ x y
def snd (L : ℤ) (y c : Z n) := 2*L*atN y 1-K₀ y y+4*K₀ c y
namespace Frame
variable (d : Frame n)

lemma rr : K₀ d.r d.r=d.L*atN d.r 0 := d.kr d.r

lemma rf (i : ℕ) (hl : 1 ≤ i) (hu : i≤3) :
    K₀ d.r (d.f i)=0 ∧ X₀ d.r (d.f i)=0 ∧ Y₀ d.r (d.f i)=0 ∧
    K₀ (d.f i) d.r=0 ∧ X₀ (d.f i) d.r=0 ∧ Y₀ (d.f i) d.r=0 := by
  have a:=d.kr (d.f i)
  rw [d.f0 i hl hu,mul_zero] at a
  have b:=d.fx i hl hu
  have c:=d.fy i hl hu
  exact ⟨a,b,c,(DiatomicRep.symm _ _ _).trans a,(DiatomicRep.symm _ _ _).trans b,
    (DiatomicRep.symm _ _ _).trans c⟩

lemma norm2 : (4:ℤ) ∣ K₀ d.c d.c := by
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  all_goals
    simp only [c,kz,xz,yz,left,right,ls,rs,zl,zr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma norm4 : (4:ℤ) ∣ K₀ d.cc4 d.cc4 := by
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  all_goals
    simp only [cc4,kz,xz,yz,left,right,ls,rs,zl,zr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma fst2 : (16:ℤ) ∣ fst d.L d.x-(-2*K₀ d.r d.r-3*X₀ d.r d.r) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [x,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma off2 : (16:ℤ) ∣ off d.L d.x d.y-(K₀ d.r d.r+2*X₀ d.r d.r+Y₀ d.r d.r) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [x,y,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma snd2 : (32:ℤ) ∣ snd d.L d.y d.c-(-X₀ d.r d.r-Y₀ d.r d.r+16) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [y,c,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma fst4 : (16:ℤ) ∣ fst d.L d.xx4-(4*K₀ d.r d.r-18*X₀ d.r d.r-3*Y₀ d.r d.r) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [xx4,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma off4 : (16:ℤ) ∣ off d.L d.xx4 d.yy4-(10*X₀ d.r d.r+4*Y₀ d.r d.r) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [xx4,yy4,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

lemma snd4 : (32:ℤ) ∣ snd d.L d.yy4 d.cc4-(-2*K₀ d.r d.r-3*X₀ d.r d.r-Y₀ d.r d.r) := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩:=d.atx
  simp only [fst,off,snd,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
  obtain ⟨k1,x1,y1,l1,g1,h1⟩:=d.rf 1 le_rfl (by decide)
  obtain ⟨k2,x2,y2,l2,g2,h2⟩:=d.rf 2 (by decide) (by decide)
  obtain ⟨k3,x3,y3,l3,g3,h3⟩:=d.rf 3 (by decide) le_rfl
  have a:=d.d2
  have b:=d.d3
  have i:=d.d4
  have o:=d.d5
  have p:=d.d6
  have u:=d.m0 2
  have v:=d.m0 3
  have e2:=d.e 2
  have e3:=d.e 3
  have e4:=d.e 4
  have e5:=d.e 5
  simp only [Nat.reduceAdd] at e2 e3 e4 e5
  cases t:d.α <;> simp only [t,Bool.false_eq_true,if_true,if_false] at b
  all_goals
    simp only [yy4,cc4,kz,xz,yz,U,V,t,Bool.false_eq_true,if_true,if_false,left,right,ls,rs,zl,zr,
      k1,k2,k3,x1,x2,x3,y1,y2,y3,l1,l2,l3,g1,g2,g3,h1,h2,h3,d.rr,
      d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
      d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
      d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
      d.xx 1 1 (by decide) (by decide),d.xx 1 2 (by decide) (by decide),d.xx 1 3 (by decide) (by decide),
      d.xx 2 1 (by decide) (by decide),d.xx 2 2 (by decide) (by decide),d.xx 2 3 (by decide) (by decide),
      d.xx 3 1 (by decide) (by decide),d.xx 3 2 (by decide) (by decide),d.xx 3 3 (by decide) (by decide),
      d.yy 1 1 (by decide) (by decide),d.yy 1 2 (by decide) (by decide),d.yy 1 3 (by decide) (by decide),
      d.yy 2 1 (by decide) (by decide),d.yy 2 2 (by decide) (by decide),d.yy 2 3 (by decide) (by decide),
      d.yy 3 1 (by decide) (by decide),d.yy 3 2 (by decide) (by decide),d.yy 3 3 (by decide) (by decide),
      Nat.reduceAdd,mul_zero,zero_mul,zero_add,add_zero,sub_zero]
    ring_nf
    omega

end Frame
end
end DiatomicRay

theorem stern_diatomic_corner_responses {n : ℕ} (d : DiatomicRay.Frame n) :
    DiatomicRay.approx d.y d.L 1 ∧ DiatomicRay.approx d.yy4 d.L 1 ∧
    ((32:ℤ) ∣ DiatomicRay.snd d.L d.y d.c -
      (-DiatomicRay.X d.r d.r-DiatomicRay.Y d.r d.r+16)) ∧
    ((32:ℤ) ∣ DiatomicRay.snd d.L d.yy4 d.cc4 -
      (-2*DiatomicRay.K d.r d.r-3*DiatomicRay.X d.r d.r-DiatomicRay.Y d.r d.r)) := by
  exact ⟨d.apy,d.apyy4,d.snd2,d.snd4⟩
