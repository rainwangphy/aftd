import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredRedoubling
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicCornerResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicDyadicComplementaryLifts
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicFilteredTwoLifts
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedLift
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt

/-!
# stern_diatomic_four_column_responses

Topic: elementary_number_theory   Node: 5fe77ffd04db

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. A higher precision criterion for nonvanishing on the half grid via the principal inverse corner of the three-term filter.

At every positive multiple of eight, there are four integral columns for the unshifted half-filter with an odd right hand side at the first coordinate satisfying the relations of DiatomicCube.Scheme.Law and all pairings of DiatomicCube.Scheme.Bits. The relations give two higher precision responses and eliminate their unknown quadratic errors.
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

lemma el (g : ℕ → ℤ) (x y : Z n) (i : ℕ) : ev g (x+y) i=ev g x i+ev g y i := by
  simp only [ev,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma es (g : ℕ → ℤ) (x : Z n) (a : ℤ) (i : ℕ) : ev g (a • x) i=a*ev g x i := by
  simp only [ev,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _=>by ring
lemma en (g : ℕ → ℤ) (x y : Z n) (i : ℕ) : ev g (x-y) i=ev g x i-ev g y i := by
  simp only [ev,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
lemma ln (g : ℕ → ℤ) (x y z : Z n) : form g (x-y) z=form g x z-form g y z := by
  simp only [form,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]
lemma rn (g : ℕ → ℤ) (x y z : Z n) : form g z (x-y)=form g z x-form g z y := by
  simp only [form,Pi.sub_apply,sub_mul,mul_sub,Finset.sum_sub_distrib]

def row (x y : Z n) (i : ℕ) := ev s x i+ev s y i+ev s y (i+1)
lemma rowSum (x y : Z n) (i : ℕ) :
    row x y i+row x y (i+1)+row x y (i+2)=
      2*(ev b x i+ev b y i+ev b y (i+1)) := by
  have h:=ev2 y (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h
  unfold row
  simp only [Nat.add_assoc,Nat.reduceAdd]
  have g:=ev2 x i
  have f:=ev2 y i
  omega

lemma wave (x y : Z n) (h : ∀ i,i+1 < n → (2:ℤ) ∣ ev b x i+ev b y i+ev b y (i+1))
    (a d : ℤ) (ha : row x y 0=2*a) (hd : row x y 1=2*d)
    (i : ℕ) (hi : i ≤ n) :
    (4:ℤ) ∣ row x y i-2*((d-a)*s i+a*s (i+1)) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases g : 2 ≤ i
    · let j:=i-2
      have hj : i=j+2:=by omega
      have z:=h j (by omega)
      have t:=rowSum x y j
      have f:=ih j (by omega) (by omega)
      have l:=ih (j+1) (by omega) (by omega)
      have r (k : ℕ) (w : ℤ) : (2:ℤ) ∣ w*s k+w*s (k+1)+w*s (k+2) := by
        rw [←mul_add,←mul_add,DiatomicLift.two]
        exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
      have r0:=r j (d-a)
      have r1:=r (j+1) a
      rw [hj]
      simp only [Nat.add_assoc,Nat.reduceAdd] at l r1 ⊢
      omega
    have s0 : s 0=0:=DiatomicPair.b0
    have s1 : s 1=1:=DiatomicPair.b1
    have s2 : s 2=1:=(DiatomicLift.even 1).trans s1
    interval_cases i <;> simp only [s0,s1,s2,Nat.reduceAdd,mul_zero,mul_one,zero_add] <;> omega

lemma testRow (x y z : Z n) (h : ∀ i,i+1 < n → (2:ℤ) ∣ ev b x i+ev b y i+ev b y (i+1))
    (a d : ℤ) (ha : row x y 0=2*a) (hd : row x y 1=2*d)
    (i : ℕ) (hi : i ≤ 1) :
    (4:ℤ) ∣ form (DiatomicRep.A i) x z+form (DiatomicRep.A i) y z+
      form (DiatomicRep.A (i+1)) y z-2*((d-a)*ev s z i+a*ev s z (i+1)) := by
  unfold DiatomicRep.A
  rw [eval,eval,eval]
  conv => arg 2;rhs;unfold ev
  simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  simp only [←mul_assoc,←add_mul,←sub_mul,←Nat.add_assoc]
  exact dvd_mul_of_dvd_left (wave x y h a d ha hd _ (by omega)) _

lemma shiftSquare (x y : Z n) (h : ∀ i,i+1 < n → (2:ℤ) ∣ ev b x i+ev b y i+ev b y (i+1))
    (h0 : (2:ℤ) ∣ row x y 0) (h1 : (2:ℤ) ∣ row x y 1) :
    (4:ℤ) ∣ X₀ x x+2*X₀ x y+2*Y₀ x y+2*K₀ y y+Y₀ y y := by
  obtain ⟨a,ha⟩:=h0
  obtain ⟨d,hd⟩:=h1
  have f:=testRow x y x h a d ha hd 0 (by decide)
  have g:=testRow x y y h a d ha hd 0 (by decide)
  have l:=testRow x y y h a d ha hd 1 le_rfl
  have r : X₀ y y+Y₀ y y+form (DiatomicRep.A 2) y y=2*K₀ y y := by
    unfold DiatomicRep.A DiatomicRep.B
    rw [eval,eval,eval,eval,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [←add_mul,←add_mul,Nat.add_zero,ev2,mul_assoc]
  norm_num only [Nat.reduceAdd] at f g l
  rw [DiatomicRep.symm _ y x,DiatomicRep.symm _ y x] at f
  have t : (4:ℤ) ∣ 2*(d-a)*row x y 0+2*a*row x y 1 := by
    rw [ha,hd];exact ⟨(d-a)*a+a*d,by ring⟩
  simp only [row,Nat.reduceAdd,mul_add,sub_mul,mul_sub] at t f g l
  ring_nf at t f g l r ⊢
  omega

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

lemma atUnit (g : ℕ → ℤ) (a : ℕ) (x : Z n) (i : Fin n) :
    form (fun j=>g (j+a)) x (Pi.single i 1)=ev g x (i.val+a) := by
  rw [eval]
  change dotProduct _ (Pi.single i (1:ℤ))=_
  rw [dotProduct_single,mul_one]

lemma solve64 (n4 : n%4=0) (r U : Z n) (a : ℕ)
    (h : ∀ z, (4:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z) :
    ∃ p : Z n, ∀ z, (64:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z-4*K₀ p z := by
  have f (i : Fin n) : (4:ℤ) ∣ ev s r (i.val+a)-2*ev b U i.val := by
    have t:=h (Pi.single i 1)
    unfold DiatomicRep.A DiatomicRep.B at t
    rw [atUnit,atUnit,Nat.add_zero] at t
    exact t
  choose y hy using f
  obtain ⟨c,e,he⟩:=((Int.prime_two.coprime_iff_not_dvd.mpr (oddD n4)).pow_left (m:=4)).symm
  change c*(full n).det+e*16=1 at he
  let p : Z n:= c • ((full n).adjugate *ᵥ y)
  have g (i : Fin n) : ev b p i.val=c*(full n).det*y i := by
    rw [←applyRow]
    change (full n *ᵥ p) i=_
    simp only [p,mulVec_smul,mulVec_mulVec,mul_adjugate,smul_mulVec,one_mulVec,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨p,fun z=>?_⟩
  unfold DiatomicRep.A DiatomicRep.B
  rw [eval,eval,eval,Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [Nat.add_zero,←mul_assoc,←mul_assoc,←sub_mul,←sub_mul,hy,g]
  apply dvd_mul_of_dvd_left
  refine ⟨e*y i,?_⟩
  linear_combination -4*y i*he

def Aligned (d : Frame n) := ∀ (g : ℕ → ℤ) (i : ℕ), i < n →
    ev g (d.f 1) (i+1)=ev g (d.f 2) i ∧ ev g (d.f 2) (i+1)=ev g (d.f 3) i

open DiatomicPair DiatomicOrigin in
lemma alignedFrame (j : ℕ) : ∃ d : Frame (8*j+8), Aligned d := by
  obtain ⟨u,v,hp,_,ht⟩:=stern_diatomic_filtered_two_lifts j
  let n:=8*j+8
  have hv : n=4*(2*j+1)+4:=by unfold n;omega
  have hn : n%4=0:=by omega
  have hn0 : 0 < n:=by omega
  obtain ⟨r,L,ho,kr,hr⟩:=solution hn hn0
  have p:=hp.oddPair
  have k3 : (2:ℤ) ∣ T2 (E v) 3 := by
    have h:=pairCol p hv 2 (by decide) (by decide) (DiatomicSecond.col n (E v) 1)

    have g:=evalK p hv 2 1 (by decide) (by decide)
    have h1 : (2:ℤ) ∣ ev s (DiatomicSecond.col n (E v) 1) 0 := by
      rw [evCol p hv (by omega),S_E]
      apply modZero
      intro i
      rw [show 2*i+3+1+0=2*i+2+1+0+1 by omega,show 2*i+4+1+0=2*i+2+1+0+2 by omega,
        DiatomicLift.two]
      exact dvd_mul_right _ _
    norm_num only [Nat.reduceAdd,Nat.reduceSub] at h g
    omega
  obtain ⟨a,ha⟩ : ∃ a : Bool, (4:ℤ) ∣ T2 (E v) 3-(if a then 0 else 2) := by
    by_cases e : (4:ℤ) ∣ T2 (E v) 3
    · exact ⟨true,by simp [e]⟩
    exact ⟨false,by simp only [Bool.false_eq_true,if_false];omega⟩
  refine ⟨⟨r,DiatomicSecond.col n (E v),L,DiatomicOrigin.M (E v) (E v),T2 (E v),a,hn0,hn,ho,kr,?_,
    fun l hl hu=>first hp rfl r hr l hl hu 0 (by decide),
    fun l hl hu=>first hp rfl r hr l hl hu 1 le_rfl,
    fun l h z=>silent p hv l h z 0,fun l h z=>silent p hv l h z 1,
    pairCol p hv 2 le_rfl (by decide),pairCol p hv 3 (by decide) le_rfl,
    evalK p hv, fun l i=>evalM p hv l i 0,fun l i=>evalM p hv l i 1,
    twice _,meven _,diagT v 1,ha,diagT v 2,cross v ht,diagT v 3,normSum hp,
    sameW p hv r L ho kr hr,fun z=>expandW p hv z 0 (by decide),
    fun z=>expandW p hv z 1 le_rfl⟩,?_⟩
  · intro l hl _
    rw [atN,dif_pos hn0]
    exact colZero _ _ hl _ rfl
  intro g i hi
  change ev g (DiatomicSecond.col n (E v) 1) (i+1)=ev g (DiatomicSecond.col n (E v) 2) i ∧
    ev g (DiatomicSecond.col n (E v) 2) (i+1)=ev g (DiatomicSecond.col n (E v) 3) i
  rw [evCol p hv (by omega),evCol p hv (by omega),evCol p hv (by omega),evCol p hv (by omega)]
  constructor <;> congr 1 <;> funext t <;> congr 1 <;> omega

lemma adjacent {d : Frame n} (h : Aligned d) (z : Z n) :
    Y₀ (d.f 1) z=X₀ (d.f 2) z ∧ Y₀ (d.f 2) z=X₀ (d.f 3) z := by
  unfold DiatomicRep.A
  rw [eval,eval,eval,eval]
  constructor
  · exact Finset.sum_congr rfl fun i _ => by simp only [Nat.add_zero,(h s _ i.isLt).1]
  · exact Finset.sum_congr rfl fun i _ => by simp only [Nat.add_zero,(h s _ i.isLt).2]

structure Lift (d : Frame n) where
  adj : Aligned d
  p : Z n
  q : Z n
  w : Z n
  hw : d.r=d.f 1+d.f 2+d.f 3+(2:ℤ) • w
  pu : ∀ z, (64:ℤ) ∣ X₀ d.r z-2*K₀ d.U z-4*K₀ p z
  qv : ∀ z, (64:ℤ) ∣ Y₀ d.r z-2*K₀ d.V z-4*K₀ q z

lemma lifted (d : Frame n) (ha : Aligned d) : Nonempty (Lift d) := by
  obtain ⟨p,hp⟩:=solve64 d.hn4 d.r d.U 0 (fun z=>(d.responses z).1)
  obtain ⟨q,hq⟩:=solve64 d.hn4 d.r d.V 1 (fun z=>(d.responses z).2)
  obtain ⟨w,hw⟩:=d.rwit
  exact ⟨⟨ha,p,q,w,hw,hp,hq⟩⟩

def aa (d : Frame n) : ℤ:=if d.α then 1 else 0
def bb (d : Frame n) : ℤ:=if d.α then 0 else 1
def sc (d : Frame n) := d.f 1+bb d • d.f 3
def ww (d : Frame n) := d.f 1+d.f 2+d.f 3

namespace Lift
variable {d : Frame n} (l : Lift d)
def u := (2:ℤ) • d.U+(4:ℤ) • l.p
def v := (2:ℤ) • d.V+(4:ℤ) • l.q
def t (d : Frame n) := (4:ℤ) • sc d

lemma kp (j : ℕ) (h : 1 ≤ j) (g : j ≤ 3) :
    (32:ℤ) ∣ K₀ d.U (d.f j)+2*K₀ l.p (d.f j) := by
  have f:=l.pu (d.f j)
  rw [d.fx j h g] at f
  omega
lemma kq (j : ℕ) (h : 1 ≤ j) (g : j ≤ 3) :
    (32:ℤ) ∣ K₀ d.V (d.f j)+2*K₀ l.q (d.f j) := by
  have f:=l.qv (d.f j)
  rw [d.fy j h g] at f
  omega

lemma moments :
    (2:ℤ) ∣ ev s l.p 0-1 ∧ (2:ℤ) ∣ ev s l.p 1-bb d ∧
    (2:ℤ) ∣ ev s l.q 0-1 ∧ (2:ℤ) ∣ ev s l.q 1-bb d := by
  have a:=l.kp 2 (by decide) (by decide)
  have b:=l.kp 3 (by decide) (by decide)
  have c:=l.kq 2 (by decide) (by decide)
  have f:=l.kq 3 (by decide) (by decide)
  have ap:=d.p l.p
  have bp:=d.q l.p
  have aq:=d.p l.q
  have bq:=d.q l.q
  have t:=d.d3
  have t4:=d.d4
  have t5:=d.d5
  have t6:=d.d6
  rw [DiatomicRep.symm] at ap bp aq bq
  cases e:d.α <;> simp only [Frame.U,Frame.V,bb,e,Bool.false_eq_true,if_true,if_false,left,
    d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
    d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
    d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),Nat.reduceAdd] at a b c f t ⊢ <;> omega

lemma periodic (i : ℕ) (h : i+1 < n) :
    (2:ℤ) ∣ ev b (l.p-aa d • d.f 2) i + ev b (l.q-l.w) i + ev b (l.q-l.w) (i+1) := by
  have u (j : ℕ) (g : j < n) :
      (64:ℤ) ∣ ev s d.r j-2*ev b d.U j-4*ev b l.p j := by
    have a:=l.pu (Pi.single (⟨j,g⟩ : Fin n) 1)
    unfold DiatomicRep.A DiatomicRep.B at a
    rw [atUnit,atUnit,atUnit,Nat.add_zero] at a
    exact a
  have v (j : ℕ) (g : j < n) :
      (64:ℤ) ∣ ev s d.r (j+1)-2*ev b d.V j-4*ev b l.q j := by
    have a:=l.qv (Pi.single (⟨j,g⟩ : Fin n) 1)
    unfold DiatomicRep.A DiatomicRep.B at a
    rw [atUnit,atUnit,atUnit,Nat.add_zero] at a
    exact a
  have a:=u i (by omega)
  have b:=v i (by omega)
  have c:=v (i+1) h
  have f:=ev2 d.r i
  have g:=d.kr (Pi.single (⟨i+1,h⟩ : Fin n) 1)
  unfold DiatomicRep.B at g
  rw [atUnit,atN,dif_pos d.hn,Pi.single_eq_of_ne (by simp [Fin.ext_iff]),mul_zero] at g
  change ev DiatomicRep.b d.r (i+1)=0 at g
  have m:=congrArg (fun z=>ev DiatomicRep.b z i) l.hw
  have o:=congrArg (fun z=>ev DiatomicRep.b z (i+1)) l.hw
  obtain ⟨k1,k2⟩:=l.adj DiatomicRep.b i (by omega)
  cases e:d.α <;> simp only [Frame.U,Frame.V,aa,e,Bool.false_eq_true,if_true,if_false,
    el,es,en,one_mul,zero_mul,Nat.add_assoc,Nat.reduceAdd] at a b c m o ⊢ <;> omega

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
lemma wt :
    (2:ℤ) ∣ ev s l.w 0-aa d ∧ (2:ℤ) ∣ ev s l.w 1-1 := (d.pairW l.w l.hw).2

lemma init :
    (2:ℤ) ∣ row (l.p-aa d • d.f 2) (l.q-l.w) 0 ∧
    (2:ℤ) ∣ row (l.p-aa d • d.f 2) (l.q-l.w) 1 := by
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  obtain ⟨w0,w1⟩:=l.wt
  have f (i : ℕ) (h : i < n) : (2:ℤ) ∣ ev s (d.f 2) i := by
    have t:=d.sx 2 (by decide) (Pi.single (⟨i,h⟩ : Fin n) 1)
    unfold DiatomicRep.A at t
    rw [atUnit,Nat.add_zero] at t
    exact t
  have hn:=d.hn
  have hn4:=d.hn4
  have f0:=f 0 (by omega)
  have f1:=f 1 (by omega)
  have e:=ev2 l.q 0
  have g:=ev2 l.w 0
  cases t:d.α <;> simp only [row,aa,bb,t,Bool.false_eq_true,if_false,if_true,
    Nat.reduceAdd,en,es,zero_mul,one_mul] at w0 p1 q1 e g ⊢ <;> omega

lemma quadratic :
    (4:ℤ) ∣ 3*X₀ l.p l.p+Y₀ l.q l.q+Y₀ l.w l.w-aa d*d.m 4 := by
  have g:=shiftSquare _ _ l.periodic l.init.1 l.init.2
  have k:=par (l.q-l.w)
  have e:=ev2 (l.q-l.w) 0
  have sx:=d.sx 2 (by decide) l.p
  have tx:=d.sx 2 (by decide) (l.q-l.w)
  have ty:=d.sy 2 (by decide) (l.q-l.w)
  have f:=d.xx 2 2 (by decide) (by decide)
  have m4:=d.m0 4
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  obtain ⟨w0,w1⟩:=l.wt
  have x:=formPer l.p (l.q-l.w) _ _ p0 p1
  have y:=formPer1 l.p (l.q-l.w) _ _ p0 p1
  have z:=formPer1 l.q l.w _ _ q0 q1
  have j:=formPer l.p l.p _ _ p0 p1
  simp only [ln,ls,rn,rs,DiatomicRep.symm _ l.p (d.f 2),DiatomicRep.symm _ l.w l.q] at g tx ty x y k
  cases t:d.α <;> simp only [aa,bb,t,Bool.false_eq_true,if_true,if_false,one_mul,zero_mul,en,
    zero_sub,neg_mul,sub_self,neg_one_mul,Nat.reduceAdd] at g x y z j p1 q1 w0 f e k ⊢ <;> omega

lemma yrr : Y₀ d.r d.r=4*Y₀ l.w l.w-Y₀ (ww d) (ww d) := by
  have r : Y₀ d.r (ww d)=0 := by
    rw [ww,right,right,d.fy 1 (by decide) (by decide),d.fy 2 (by decide) (by decide),
      d.fy 3 (by decide) (by decide),add_zero,add_zero]
  have h : d.r=ww d+(2:ℤ) • l.w:=l.hw
  rw [h,left,ls,DiatomicRep.symm _ l.w (ww d)] at r
  rw [h,left,ls,right,right,rs,rs,DiatomicRep.symm _ l.w (ww d)]
  linear_combination 2*r

end Lift

lemma halfA (d : Frame n) (ha : Aligned d) (z : Z n) :
    X₀ d.U z+X₀ d.V z+Y₀ d.V z =
      2*K₀ (d.f 1+d.f 2) z-2*aa d*X₀ (d.f 2) z ∧
    X₀ d.U z+Y₀ d.U z+Y₀ d.V z =
      2*K₀ (d.f 1+bb d • d.f 2) z+2*aa d*Y₀ (d.f 3) z := by
  obtain ⟨r,t⟩:=adjacent ha z
  have e:=d.ex z
  have f:=d.ey z
  simp only [left] at e f
  cases tt:d.α <;> simp only [Frame.U,Frame.V,aa,bb,tt,Bool.false_eq_true,if_true,if_false,
    left,ls,zero_mul,one_mul,mul_zero,mul_one] <;> omega

namespace Lift
variable {d : Frame n} (l : Lift d)
lemma cross :
    (4:ℤ) ∣ X₀ d.U l.p+X₀ d.V l.p+Y₀ d.V l.p+
      (X₀ d.U l.q+Y₀ d.U l.q+Y₀ d.V l.q)+
      K₀ d.U (d.f 1+d.f 2)+K₀ d.V (d.f 1+bb d • d.f 2) := by
  have e:=(halfA d l.adj l.p).1
  have f:=(halfA d l.adj l.q).2
  have p1:=l.kp 1 (by decide) (by decide)
  have p2:=l.kp 2 (by decide) (by decide)
  have q1:=l.kq 1 (by decide) (by decide)
  have q2:=l.kq 2 (by decide) (by decide)
  have x:=d.sx 2 (by decide) l.p
  have y:=d.sy 3 (by decide) l.q
  rw [DiatomicRep.symm (DiatomicRep.B 0) _ l.p] at e
  rw [DiatomicRep.symm (DiatomicRep.B 0) _ l.q] at f
  cases t:d.α <;> simp only [aa,bb,t,Bool.false_eq_true,if_true,if_false,right,rs,
    zero_mul,one_mul,mul_zero,mul_one] at e f ⊢ <;> omega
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
structure Base (n : ℕ) where
  r : Z n
  u : Z n
  v : Z n
  t : Z n
  L : ℤ
  hn : 0 < n
  kr : ∀ z, K₀ r z=L*atN z 0

structure Law (b : Base n) : Prop where
  ar : ∀ z, (64:ℤ) ∣ X₀ b.r z-K₀ b.u z
  dr : ∀ z, (64:ℤ) ∣ Y₀ b.r z-K₀ b.v z
  ku : ∀ z, (2:ℤ) ∣ K₀ b.u z
  kv : ∀ z, (2:ℤ) ∣ K₀ b.v z
  kt : ∀ z, (4:ℤ) ∣ K₀ b.t z
  au : ∀ z, (4:ℤ) ∣ X₀ b.u z
  av : ∀ z, (4:ℤ) ∣ X₀ b.v z
  du : ∀ z, (4:ℤ) ∣ Y₀ b.u z
  dv : ∀ z, (4:ℤ) ∣ Y₀ b.v z
  at8 : ∀ z, (8:ℤ) ∣ X₀ b.t z
  dt8 : ∀ z, (8:ℤ) ∣ Y₀ b.t z
  t8 : ∀ z, (8:ℤ) ∣ X₀ b.u z+X₀ b.v z+Y₀ b.v z-K₀ b.t z
  r8 : ∀ z, (8:ℤ) ∣ X₀ b.u z+Y₀ b.u z+Y₀ b.v z-4*K₀ b.r z

set_option maxRecDepth 8000

structure Bits (b : Base n) : Prop where
  k00 : (8:ℤ) ∣ K₀ b.r b.r-4
  k01 : (8:ℤ) ∣ K₀ b.r b.u-4
  k02 : (8:ℤ) ∣ K₀ b.r b.v-4
  k03 : K₀ b.r b.t=0
  k11 : (16:ℤ) ∣ K₀ b.u b.u
  k12 : (16:ℤ) ∣ K₀ b.u b.v
  k13 : (8:ℤ) ∣ K₀ b.u b.t
  k22 : (16:ℤ) ∣ K₀ b.v b.v
  k23 : (8:ℤ) ∣ K₀ b.v b.t
  k33 : (16:ℤ) ∣ K₀ b.t b.t
  a11 : (8:ℤ) ∣ X₀ b.u b.u
  a12 : (8:ℤ) ∣ X₀ b.u b.v
  a13 : (16:ℤ) ∣ X₀ b.u b.t
  a22 : (8:ℤ) ∣ X₀ b.v b.v
  a23 : (16:ℤ) ∣ X₀ b.v b.t
  a33 : (32:ℤ) ∣ X₀ b.t b.t
  d11 : (8:ℤ) ∣ Y₀ b.u b.u
  d12 : (8:ℤ) ∣ Y₀ b.u b.v
  d13 : (16:ℤ) ∣ Y₀ b.u b.t
  d22 : (8:ℤ) ∣ Y₀ b.v b.v
  d23 : (16:ℤ) ∣ Y₀ b.v b.t
  d33 : (32:ℤ) ∣ Y₀ b.t b.t
  low : (32:ℤ) ∣ X₀ b.u b.u-X₀ b.v b.v+Y₀ b.u b.u-2*Y₀ b.u b.v
  high : (64:ℤ) ∣ 4*K₀ b.r b.v+2*K₀ b.v b.v+3*X₀ b.u b.u-2*X₀ b.u b.v-
    2*X₀ b.v b.v+2*Y₀ b.u b.u+6*Y₀ b.u b.v+5*Y₀ b.v b.v+
    2*X₀ b.u b.t+2*Y₀ b.u b.t+2*Y₀ b.v b.t-Y₀ b.t b.t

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

open Scheme
namespace Lift
variable {d : Frame n} (l : Lift d)
def base : Base n := ⟨d.r,l.u,l.v,t d,d.L,d.hn,d.kr⟩

lemma us (z : Z n) :
    (2:ℤ) ∣ K₀ l.u z ∧ (2:ℤ) ∣ K₀ l.v z ∧ (4:ℤ) ∣ K₀ (t d) z ∧
    (4:ℤ) ∣ X₀ l.u z ∧ (4:ℤ) ∣ X₀ l.v z ∧
    (4:ℤ) ∣ Y₀ l.u z ∧ (4:ℤ) ∣ Y₀ l.v z ∧
    (8:ℤ) ∣ X₀ (t d) z ∧ (8:ℤ) ∣ Y₀ (t d) z := by
  obtain ⟨ex,fx,ey,fy⟩:=d.mute z
  have a:=d.sx 1 (by decide) z
  have b:=dvd_mul_of_dvd_right (d.sx 3 (by decide) z) (bb d)
  have c:=d.sy 1 (by decide) z
  have e:=dvd_mul_of_dvd_right (d.sy 3 (by decide) z) (bb d)
  simp only [u,v,t,sc,left,ls]
  omega

lemma higher (z : Z n) :
    (8:ℤ) ∣ X₀ l.u z+X₀ l.v z+Y₀ l.v z-K₀ (t d) z ∧
    (8:ℤ) ∣ X₀ l.u z+Y₀ l.u z+Y₀ l.v z-4*K₀ d.r z := by
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  have xp:=formPer l.p z _ _ p0 p1
  have xq:=formPer l.q z _ _ q0 q1
  have yp:=formPer1 l.p z _ _ p0 p1
  have yq:=formPer1 l.q z _ _ q0 q1
  have pp:=d.p z
  have pq:=d.q z
  have sx:=d.sx 2 (by decide) z
  have sy:=d.sy 3 (by decide) z
  obtain ⟨e,f⟩:=halfA d l.adj z
  rw [l.hw]
  cases a:d.α <;> simp only [u,v,t,sc,left,ls,aa,bb,a,Bool.false_eq_true,
    if_true,if_false,one_mul,zero_mul,mul_one,mul_zero,sub_self,neg_mul,zero_sub] at xp xq yp yq e f ⊢ <;> omega

lemma law : Law l.base := by
  constructor
  · intro z
    have h:=l.pu z
    simp only [base,u,left,ls]
    omega
  · intro z
    have h:=l.qv z
    simp only [base,v,left,ls]
    omega
  all_goals
    intro z
    have h:=l.us z
    have f:=l.higher z
    simp only [base]
    tauto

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

open Scheme
namespace Lift
variable {d : Frame n} (l : Lift d)

lemma ordinary (g : ℕ → ℤ) (p q h i j : Z n)
    (a : ∀ z, (2:ℤ) ∣ form g h z) (b : ∀ z, (2:ℤ) ∣ form g i z)
    (c : ∀ z, (2:ℤ) ∣ form g j z) :
    let x:=(2:ℤ) • h+(4:ℤ) • p
    let y:=(2:ℤ) • i+(4:ℤ) • q
    let t:=(4:ℤ) • j
    (8:ℤ) ∣ form g x x ∧ (8:ℤ) ∣ form g x y ∧ (16:ℤ) ∣ form g x t ∧
    (8:ℤ) ∣ form g y y ∧ (16:ℤ) ∣ form g y t ∧ (32:ℤ) ∣ form g t t := by
  have e:=a h
  have f:=a i
  have l:=a j
  have m:=b i
  have r:=b j
  have u:=c j
  simp only [left,right,ls,rs]
  omega

lemma sil (d : Frame n) (z : Z n) :
    (2:ℤ) ∣ X₀ (sc d) z ∧ (2:ℤ) ∣ Y₀ (sc d) z := by
  have a:=d.sx 1 (by decide) z
  have c:=d.sy 1 (by decide) z
  have b:=dvd_mul_of_dvd_right (d.sx 3 (by decide) z) (bb d)
  have e:=dvd_mul_of_dvd_right (d.sy 3 (by decide) z) (bb d)
  simp only [sc,left,ls];omega

lemma kvals (d : Frame n) :
    (4:ℤ) ∣ K₀ d.U d.U ∧ (4:ℤ) ∣ K₀ d.U d.V ∧ (4:ℤ) ∣ K₀ d.V d.V := by
  have a:=d.d2
  have b:=d.d3
  have c:=d.d4
  have e:=d.d5
  have f:=d.d6
  cases v:d.α <;> simp only [Frame.U,Frame.V,v,Bool.false_eq_true,if_true,if_false,left,right,
    d.ff 1 1 (by decide) (by decide),d.ff 1 2 (by decide) (by decide),d.ff 1 3 (by decide) (by decide),
    d.ff 2 1 (by decide) (by decide),d.ff 2 2 (by decide) (by decide),d.ff 2 3 (by decide) (by decide),
    d.ff 3 1 (by decide) (by decide),d.ff 3 2 (by decide) (by decide),d.ff 3 3 (by decide) (by decide),
    Nat.reduceAdd] at b ⊢ <;> omega

lemma vv : (32:ℤ) ∣ K₀ l.v l.v-4*K₀ d.V d.V-16*aa d := by
  obtain ⟨_,_,q0,q1⟩:=l.moments
  have a:=par l.q
  have e:=ev2 l.q 0
  have p:=d.p l.q
  have q:=d.q l.q
  simp only [v,left,right,ls,rs,DiatomicRep.symm _ l.q d.V]
  cases c:d.α <;> simp only [Frame.V,aa,bb,c,Bool.false_eq_true,if_true,if_false,left,Nat.reduceAdd]
    at q1 e ⊢ <;> omega

lemma gram (lo : (32:ℤ) ∣ X₀ l.u l.u-X₀ l.v l.v+Y₀ l.u l.u-2*Y₀ l.u l.v)
    (hi : (64:ℤ) ∣ 4*K₀ d.r l.v+2*K₀ l.v l.v+3*X₀ l.u l.u-2*X₀ l.u l.v-
    2*X₀ l.v l.v+2*Y₀ l.u l.u+6*Y₀ l.u l.v+5*Y₀ l.v l.v+
    2*X₀ l.u (t d)+2*Y₀ l.u (t d)+2*Y₀ l.v (t d)-Y₀ (t d) (t d)) : Bits l.base := by
  obtain ⟨r,x,y⟩:=d.vals
  have h:=l.law.ar d.r
  have f:=l.law.dr d.r
  simp only [base,DiatomicRep.symm _ l.u d.r,DiatomicRep.symm _ l.v d.r] at h f
  obtain ⟨kx,kz,ky⟩:=kvals d
  obtain ⟨x1,x2,x3,x4,x5,x6⟩:=ordinary (DiatomicRep.A 0) l.p l.q d.U d.V (sc d)
    (fun z=>(d.mute z).1) (fun z=>(d.mute z).2.1) (fun z=>(sil d z).1)
  obtain ⟨y1,y2,y3,y4,y5,y6⟩:=ordinary (DiatomicRep.A 1) l.p l.q d.U d.V (sc d)
    (fun z=>(d.mute z).2.2.1) (fun z=>(d.mute z).2.2.2) (fun z=>(sil d z).2)
  have cp : (2:ℤ) ∣ K₀ l.p d.V := by
    have h2:=l.kp 2 (by decide) (by decide)
    have h3:=l.kp 3 (by decide) (by decide)
    cases j:d.α <;> simp only [Frame.V,j,Bool.false_eq_true,if_true,if_false,right] at kz ⊢ <;> omega
  have cq : (2:ℤ) ∣ K₀ d.U l.q := by
    have h1:=l.kq 1 (by decide) (by decide)
    have h2:=l.kq 2 (by decide) (by decide)
    have h3:=l.kq 3 (by decide) (by decide)
    rw [DiatomicRep.symm] at kz ⊢
    cases j:d.α <;> simp only [Frame.U,j,Bool.false_eq_true,if_true,if_false,right] at kz ⊢ <;> omega
  refine ⟨r,?_,?_,?_,?_,?_,?_,?_,?_,?_,x1,x2,x3,x4,x5,x6,y1,y2,y3,y4,y5,y6,lo,hi⟩
  · change (8:ℤ) ∣ K₀ d.r l.u-4
    omega
  · change (8:ℤ) ∣ K₀ d.r l.v-4
    omega
  · simp only [getMul,getAdd,base,t,sc,right,rs,d.kr,d.f0 1 (by decide) (by decide),d.f0 3 (by decide) (by decide),
      mul_zero,add_zero]
  all_goals simp only [base,u,v,t,left,right,ls,rs,DiatomicRep.symm _ l.p d.U,
    DiatomicRep.symm _ l.q d.V] <;> omega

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
open Scheme
namespace Lift
variable {d : Frame n} (l : Lift d)

def lform (d : Frame n) :=
  X₀ d.U d.U-X₀ d.V d.V+Y₀ d.U d.U-2*Y₀ d.U d.V+4*aa d

def hform (d : Frame n) :=
  -Y₀ (ww d) (ww d)+2*K₀ d.V d.V+8*aa d+
  3*X₀ d.U d.U-2*X₀ d.U d.V-2*X₀ d.V d.V+
  2*Y₀ d.U d.U+6*Y₀ d.U d.V+5*Y₀ d.V d.V-
  4*(K₀ d.U (d.f 1+d.f 2)+K₀ d.V (d.f 1+bb d • d.f 2))+
  4*aa d*d.m 4+4*(X₀ d.U (sc d)+Y₀ d.U (sc d)+Y₀ d.V (sc d)-Y₀ (sc d) (sc d))

lemma scalar (d : Frame n) : (8:ℤ) ∣ lform d ∧ (16:ℤ) ∣ hform d := by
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
    simp only [lform,hform,Frame.U,Frame.V,aa,bb,sc,ww,f,Bool.false_eq_true,if_true,if_false,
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

lemma terms :
    (2:ℤ) ∣ X₀ l.p l.p-1 ∧ (2:ℤ) ∣ X₀ l.p l.q-1 ∧ (2:ℤ) ∣ X₀ l.q l.q-1 ∧
    (2:ℤ) ∣ Y₀ l.p l.p-aa d ∧ (2:ℤ) ∣ Y₀ l.p l.q-aa d := by
  obtain ⟨p0,p1,q0,q1⟩:=l.moments
  have a:=formPer l.p l.p _ _ p0 p1
  have b:=formPer l.p l.q _ _ p0 p1
  have c:=formPer l.q l.q _ _ q0 q1
  have e:=formPer1 l.p l.p _ _ p0 p1
  have f:=formPer1 l.p l.q _ _ p0 p1
  cases t:d.α <;> simp only [aa,bb,t,Bool.false_eq_true,if_true,if_false,one_mul,
    zero_mul,sub_self,zero_sub,neg_mul] at a b c e f p1 q1 ⊢ <;> omega

lemma low : (32:ℤ) ∣ X₀ l.u l.u-X₀ l.v l.v+Y₀ l.u l.u-2*Y₀ l.u l.v := by
  obtain ⟨p1,p2,p3,p4⟩:=d.mute l.p
  obtain ⟨q1,q2,q3,q4⟩:=d.mute l.q
  obtain ⟨a,b,c,e,f⟩:=l.terms
  have g:=(scalar d).1
  unfold lform at g
  simp only [u,v,left,right,ls,rs,DiatomicRep.symm _ l.p d.U,
    DiatomicRep.symm _ l.p d.V,DiatomicRep.symm _ l.q d.V]
  omega

lemma high : (64:ℤ) ∣ 4*K₀ d.r l.v+2*K₀ l.v l.v+3*X₀ l.u l.u-2*X₀ l.u l.v-
    2*X₀ l.v l.v+2*Y₀ l.u l.u+6*Y₀ l.u l.v+5*Y₀ l.v l.v+
    2*X₀ l.u (t d)+2*Y₀ l.u (t d)+2*Y₀ l.v (t d)-Y₀ (t d) (t d) := by
  obtain ⟨p1,p2,p3,p4⟩:=d.mute l.p
  obtain ⟨q1,q2,q3,q4⟩:=d.mute l.q
  obtain ⟨a,b,c,e,f⟩:=l.terms
  have g:=(scalar d).2
  have r:=l.law.dr d.r
  change (64:ℤ) ∣ Y₀ d.r d.r-K₀ l.v d.r at r
  rw [DiatomicRep.symm _ l.v d.r,l.yrr] at r
  have j:=l.vv
  have k:=l.cross
  have m:=l.quadratic
  obtain ⟨s1,s2⟩:=sil d l.p
  obtain ⟨s3,s4⟩:=sil d l.q
  rw [DiatomicRep.symm] at s1 s2 s3 s4
  unfold hform at g
  rw [mul_assoc 4 (aa d) (d.m 4)] at g
  simp only [u,v,t,left,right,ls,rs,DiatomicRep.symm _ l.p d.U,
    DiatomicRep.symm _ l.p d.V,DiatomicRep.symm _ l.q d.V] at j r ⊢
  omega
end Lift
end
end DiatomicCube

theorem stern_diatomic_four_column_responses (j : ℕ) :
    ∃ b : DiatomicCube.Scheme.Base (8*j+8), ¬ (2:ℤ) ∣ b.L ∧ DiatomicCube.Scheme.Law b ∧ DiatomicCube.Scheme.Bits b := by
  obtain ⟨d,h⟩:=DiatomicCube.alignedFrame j
  obtain ⟨l⟩:=DiatomicCube.lifted d h
  exact ⟨l.base,d.odd,l.law,l.gram l.low l.high⟩
