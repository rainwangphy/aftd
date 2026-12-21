import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFirstRow
import AFTD.Kb.NumberTheory.SternDiatomicShiftedBoundaryPairing
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerSlopeWords
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicFilteredStepTwoCurvature
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_inverse_corner_periodic_coefficients

Topic: elementary_number_theory   Node: 378b5b578030

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Lower diagonal of the inverse corner under quadrupling.

For every aligned diatomic frame d of order n, there is a lift l and two integer coefficients i,j simultaneously representing its consecutive residual rows zeroRow,oneRow modulo 16 on every test column. With K the half-filter pairing, f = K(l.u,·)−2K(d.r,·) and g = K(l.v,·), the representations are if+jg and ig−j(f+g).
-/

namespace DiatomicCube
open DiatomicRay
open DiatomicRep Matrix LUMoment
open DiatomicSecond (ev)
noncomputable section
local notation "K₀" => DiatomicRep.form (DiatomicRep.B 0)
local notation "X₀" => DiatomicRep.form (DiatomicRep.A 0)
local notation "Y₀" => DiatomicRep.form (DiatomicRep.A 1)
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
lemma solve256 (n4 : n%4=0) (r U : Z n) (a : ℕ)
    (h : ∀ z, (4:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z) :
    ∃ p : Z n, ∀ z, (256:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z-4*K₀ p z := by
  have f (i : Fin n) : (4:ℤ) ∣ ev s r (i.val+a)-2*ev b U i.val := by
    have t:=h (Pi.single i 1)
    unfold DiatomicRep.A DiatomicRep.B at t
    rw [atUnit,atUnit,Nat.add_zero] at t
    exact t
  choose y hy using f
  obtain ⟨c,e,he⟩:=((Int.prime_two.coprime_iff_not_dvd.mpr (oddD n4)).pow_left (m:=6)).symm
  change c*(full n).det+e*64=1 at he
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

structure Jet (d : Frame n) extends Lift d where
  xx : Z n
  xy : Z n
  yx : Z n
  yy : Z n
  ux : ∀ z, (256:ℤ) ∣ X₀ d.r z-K₀ toLift.u z
  vy : ∀ z, (256:ℤ) ∣ Y₀ d.r z-K₀ toLift.v z
  a1 : ∀ z, (256:ℤ) ∣ X₀ toLift.u z-4*K₀ xx z
  a2 : ∀ z, (256:ℤ) ∣ X₀ toLift.v z-4*K₀ xy z
  b1 : ∀ z, (256:ℤ) ∣ Y₀ toLift.u z-4*K₀ yx z
  b2 : ∀ z, (256:ℤ) ∣ Y₀ toLift.v z-4*K₀ yy z

lemma fill (d : Frame n) (ha : Aligned d) : Nonempty (Jet d) := by
  obtain ⟨p,hp⟩:=solve256 d.hn4 d.r d.U 0 (fun z=>(d.responses z).1)
  obtain ⟨q,hq⟩:=solve256 d.hn4 d.r d.V 1 (fun z=>(d.responses z).2)
  obtain ⟨w,hw⟩:=d.rwit
  let l : Lift d:=⟨ha,p,q,w,hw,fun z=>dvd_trans (by decide : (64:ℤ)∣256) (hp z),
    fun z=>dvd_trans (by decide : (64:ℤ)∣256) (hq z)⟩
  have aux (x : Z n) (h : ℕ) (f : ∀ z, (4:ℤ) ∣ form (DiatomicRep.A h) x z) :
      ∃ u : Z n, ∀ z, (256:ℤ) ∣ form (DiatomicRep.A h) x z-4*K₀ u z := by
    simpa only [zl,mul_zero,sub_zero] using solve256 d.hn4 x 0 h (by simpa only [zl,mul_zero,sub_zero] using f)
  obtain ⟨xx,hxx⟩:=aux l.u 0 (fun z=>(l.us z).2.2.2.1)
  obtain ⟨xy,hxy⟩:=aux l.v 0 (fun z=>(l.us z).2.2.2.2.1)
  obtain ⟨yx,hyx⟩:=aux l.u 1 (fun z=>(l.us z).2.2.2.2.2.1)
  obtain ⟨yy,hyy⟩:=aux l.v 1 (fun z=>(l.us z).2.2.2.2.2.2.1)
  refine ⟨⟨l,xx,xy,yx,yy,?_,?_,hxx,hxy,hyx,hyy⟩⟩
  · intro z
    simpa only [Lift.u,left,ls,←sub_add_eq_sub_sub] using hp z
  · intro z
    simpa only [Lift.v,left,ls,←sub_add_eq_sub_sub] using hq z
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Jet
open DiatomicProbe DiatomicBatch
local notation "res" => ZMod 256
def bar (x : Z n) : DiatomicState.V 7 n := fun i=>(x i:res)
lemma castK (x y : Z n) : (K₀ x y:res)=hpair (bar x) (bar y) := by
  rw [kk,hpair]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Int.cast_sum,Int.cast_mul,
    DiatomicState.K,Matrix.of_apply,full,hankel,bar,b,DiatomicLift.t,Int.cast_natCast,Nat.zero_add,Nat.add_zero]
lemma castA (x y : Z n) (c : Bool) (hn : DiatomicState.Reg 7 n) :
    (form (DiatomicRep.A c.toNat) x y:res)=hpair (DiatomicState.step c (bar x)) (bar y) := by
  rw [combine hn]
  simp only [DiatomicRep.form,DiatomicRep.A,DiatomicState.A,Matrix.of_apply,bar,s,DiatomicLift.s,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
lemma detect (x y : DiatomicState.V 7 n) (h : ∀ z, hpair x (bar z)=hpair y (bar z))
    (hn : DiatomicState.Reg 7 n) : x=y := by
  apply hn.kinj
  funext i
  have hi : bar (Pi.single i 1 : Z n)=Pi.single i 1 := by funext j;simp [bar,Pi.single_apply]
  have e:=h (Pi.single i 1)
  rw [hi,DiatomicProbe.flip,DiatomicProbe.flip y,hpair,hpair,single_dotProduct,single_dotProduct,one_mul,one_mul] at e
  exact e
lemma follow (x y : Z n) (c : Bool) (hn : DiatomicState.Reg 7 n)
    (h : ∀ z, (256:ℤ) ∣ form (DiatomicRep.A c.toNat) x z-K₀ y z) :
    DiatomicState.step c (bar x)=bar y := by
  refine detect _ _ (fun z=>?_) hn
  rw [←castA x z c hn,←castK,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h z
variable {m a : ℕ}
lemma linkR (d : Frame (order m a)) : bar d.r = (d.L:res) • seedV m a := by
  refine detect _ _ (fun z=>?_) (regOrd ..)
  rw [←castK,d.kr,DiatomicProbe.flip, hpair, Matrix.mulVec_smul,dotProduct_smul,←hpair,unitPair,Int.cast_mul]
  simp [bar,atN,d.hn,zeroI]
lemma bridge {d : Frame (order m a)} (x y : Z (order m a)) (l r : List Bool)
    (hx : DiatomicState.run l (bar d.r)=bar x)
    (hy : DiatomicState.run r (bar d.r)=bar y) :
    (K₀ x y:res) = (d.L:res)^2 * DiatomicBatch.moment 7 m a (l++r.reverse) := by
  rw [castK,←hx,←hy,pushRun (regOrd ..),←DiatomicState.run_append,DiatomicProbe.flip,linkR,
    DiatomicState.run_scale,hpair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    ←hpair,unitPair,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  simp only [DiatomicBatch.moment,List.reverse_append,List.reverse_reverse,seedV]
lemma bridgeOdd {d : Frame (order m a)} (x y : Z (order m a)) (l r : List Bool) (c : Bool)
    (hx : DiatomicState.run l (bar d.r)=bar x)
    (hy : DiatomicState.run r (bar d.r)=bar y) :
    (form (DiatomicRep.A c.toNat) x y:res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a (l++c::r.reverse) := by
  rw [castA x y c (regOrd ..),←hx,←hy]
  change hpair (DiatomicState.run [c] _) _=_
  rw [←DiatomicState.run_append,pushRun (regOrd ..),←DiatomicState.run_append,DiatomicProbe.flip,linkR,
    DiatomicState.run_scale,hpair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    ←hpair,unitPair,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  simp only [DiatomicBatch.moment,List.reverse_append,List.reverse_reverse,seedV,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.append_assoc]
end Jet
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Jet
def wobble (n : ℕ) (g : ℕ → ℤ) :=
  ∀ i, i+1<n → (16:ℤ) ∣ g i + g (i+1) + g (i+2)
lemma twoBasis (a b c d : ℤ) (hb : ¬ 2 ∣ b) :
    ∃ i j : ℤ, (8:ℤ) ∣ c-i*a-j*b ∧ (8:ℤ) ∣ d-i*b+j*(a+b) := by
  let e:=a*(a+b)+b*b
  have he : ¬2∣e := by
    obtain ⟨y,hy⟩ : ∃ y, b=2*y+1 := ⟨b/2,by omega⟩
    rcases Int.even_or_odd a with ⟨x,hx⟩|⟨x,hx⟩
    · have : e=2*(2*x^2+2*x*y+x+2*y^2+2*y)+1:=by unfold e;rw [hx,hy];ring
      omega
    · have : e=2*(2*x^2+2*x*y+3*x+2*y^2+3*y+1)+1:=by unfold e;rw [hx,hy];ring
      omega
  obtain ⟨u,v,h⟩:=((Int.prime_two.coprime_iff_not_dvd.mpr he).pow_left (m:=3)).symm
  change u*(a*(a+b)+b*b)+v*8=1 at h
  refine ⟨u*(c*(a+b)+d*b),u*(c*b-d*a),⟨v*c,?_⟩,⟨v*d,?_⟩⟩
  · linear_combination -c*h
  · linear_combination -d*h

lemma express (hn : 1<n) (f g : ℕ → ℤ) (hf : wobble (n+1) f) (hg : wobble n g)
    (hf0 : (2:ℤ) ∣ f 0) (hf1 : (4:ℤ) ∣ f 1 - 2)
    (hg0 : (2:ℤ) ∣ g 0) (hg1 : (2:ℤ) ∣ g 1) :
    ∃ i j : ℤ, ∀ k, k ≤ n → (16:ℤ) ∣ g k - i*f k - j*f (k+1) := by
  obtain ⟨a,ha⟩:=hf0
  obtain ⟨b,hb,hb'⟩ : ∃ b, f 1=2*b ∧ ¬ 2 ∣ b := ⟨f 1/2,by omega,by omega⟩
  obtain ⟨c,hc⟩:=hg0
  obtain ⟨d,hd⟩:=hg1
  obtain ⟨i,j,h₀,h₁⟩:=twoBasis a b c d hb'
  refine ⟨i,j,?_⟩
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : 2≤k
    · let l:=k-2
      have e : k=l+2:=by omega
      have f0:=dvd_mul_of_dvd_right (hf l (by omega)) i
      have f1:=dvd_mul_of_dvd_right (hf (l+1) (by omega)) j
      have g0:=hg l (by omega)
      have x:=ih l (by omega) (by omega)
      have y:=ih (l+1) (by omega) (by omega)
      rw [e]
      simp only [mul_add,Nat.add_assoc,Nat.reduceAdd] at f0 f1 x y ⊢
      omega
    interval_cases k
    · rw [hc,ha,hb];simp only [mul_left_comm i (2:ℤ),mul_left_comm j (2:ℤ)];omega
    · have t:=dvd_mul_of_dvd_right (hf 0 (by omega)) j
      rw [ha,hb] at t
      rw [hd,hb]
      simp only [Nat.reduceAdd,mul_add,mul_left_comm i (2:ℤ),mul_left_comm j (2:ℤ)] at t h₁ ⊢
      omega

variable {d : Frame n} (t : Jet d)
def freq (d : Frame n) (k : ℕ) := ev s d.r k - (if k=0 then 2*ev b d.r 0 else 0)
lemma freq0 (d : Frame n) (i : ℕ) (h : i<n) :
    freq d i=ev s d.r i-2*ev b d.r i := by
  cases i with
  | zero => simp [freq]
  | succ i => simp [freq, Tail.kr1 d i h]
lemma freq1 (d : Frame n) (i : ℕ) : freq d (i+1)=ev s d.r (i+1) := by simp [freq]
lemma freq2 (d : Frame n) (i : ℕ) (h : i<n) :
    freq d (i+2)= -freq d i-freq d (i+1) := by
  rw [freq0 d i h,freq1,freq1]
  have e:=ev2 d.r i
  simp only [Nat.add_assoc,Nat.reduceAdd]
  omega
lemma freqHead :
    (2:ℤ) ∣ freq d 0 ∧ (4:ℤ) ∣ freq d 1-2 := by
  let z:Z n:=Pi.single (⟨0,d.hn⟩:Fin n) 1
  have e (i : ℕ) : ev s z i=s i := by
    change dotProduct (fun j : Fin n => s (j.val+i)) (Pi.single (⟨0,d.hn⟩:Fin n) (1:ℤ))=_
    rw [dotProduct_single,mul_one,Nat.zero_add]
  have p:=d.p z
  have q:=d.q z
  rw [e,show s 0=0 by simp [s,DiatomicLift.s,sternDiatomic]] at p
  rw [e,show s 1=1 by simp [s,DiatomicLift.s,sternDiatomic]] at q
  obtain ⟨u,v⟩:=d.responses z
  unfold DiatomicRep.A at u v
  unfold z at u v
  rw [atUnit] at u v
  change (4:ℤ) ∣ ev s d.r 0 - 2*K₀ d.U z at u
  change (4:ℤ) ∣ ev s d.r 1 - 2*K₀ d.V z at v
  rw [freq0 d 0 d.hn,show freq d 1=ev s d.r 1 from freq1 d 0]
  cases h:d.α <;> simp only [Frame.V,h,if_true,if_false,Bool.false_eq_true,left] at v <;> omega

def f0 (t : Jet d) (z : Z n) := K₀ t.u z-2*K₀ d.r z
def f1 (t : Jet d) (z : Z n) := K₀ t.v z
def FreqPair (t : Jet d) (g h : Z n → ℤ) (i j : ℤ) := ∀ z,
    (16:ℤ) ∣ g z-i*t.f0 z-j*t.f1 z ∧
    (16:ℤ) ∣ h z-i*t.f1 z+j*(t.f0 z+t.f1 z)
lemma recover (t : Jet d) (g : ℕ → ℤ) (g₀ g₁ : Z n → ℤ)
    (h₀ : ∀ z, g₀ z=∑ k : Fin n, g k.val*z k)
    (h₁ : ∀ z, g₁ z=∑ k : Fin n, g (k.val+1)*z k)
    (hg : wobble n g) (hg0 : (2:ℤ) ∣ g 0) (hg1 : (2:ℤ) ∣ g 1) :
    ∃ i j, t.FreqPair g₀ g₁ i j := by
  have hn:=d.hn
  have hn4:=d.hn4
  have w : wobble (n+1) (freq d) := by
    intro i hi
    rw [freq2 d i (by omega)]
    omega
  obtain ⟨i,j,h⟩:=express (by omega : 1<n) _ _ w hg (freqHead (d:=d)).1 (freqHead (d:=d)).2 hg0 hg1
  refine ⟨i,j,fun z=>?_⟩
  have xu:=dvd_mul_of_dvd_right (t.ux z) i
  have xv:=dvd_mul_of_dvd_right (t.vy z) i
  have yu:=dvd_mul_of_dvd_right (t.ux z) j
  have yv:=dvd_mul_of_dvd_right (t.vy z) j
  have u : (16:ℤ) ∣ g₀ z-i*(X₀ d.r z-2*K₀ d.r z)-j*Y₀ d.r z := by
    unfold DiatomicRep.A DiatomicRep.B
    rw [h₀,eval,eval,eval]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,Nat.add_zero,←mul_assoc,←sub_mul]
    apply Finset.dvd_sum
    intro k _
    apply dvd_mul_of_dvd_left
    have q:=h k.val k.isLt.le
    rw [freq0 _ _ k.isLt,freq1] at q
    exact q
  have v : (16:ℤ) ∣ g₁ z-i*Y₀ d.r z+j*(X₀ d.r z-2*K₀ d.r z+Y₀ d.r z) := by
    unfold DiatomicRep.A DiatomicRep.B
    rw [h₁,eval,eval,eval]
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib,Nat.add_zero,←mul_assoc,←sub_mul,←add_mul]
    apply Finset.dvd_sum
    intro k _
    have q:=h (k.val+1) k.isLt
    rw [freq2 _ _ k.isLt,freq0 _ _ k.isLt,freq1] at q
    simp only [mul_sub,mul_neg,mul_add] at q
    apply dvd_mul_of_dvd_left
    simp only [mul_add,mul_sub]
    omega
  simp only [f0,f1,mul_sub,mul_add] at xu xv yu yv u v ⊢
  omega
end Jet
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Jet
open DiatomicProbe DiatomicBatch
local notation "res" => ZMod 256
variable {m a : ℕ} {d : Frame (order m a)} (t : Jet d)
def total {n : ℕ} {d : Frame n} (t : Jet d) :=
  6*Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  4*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  4*K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  14*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  21*Y₀ t.v t.v +
  4*X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  2*K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  4*X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  12*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) +
  18*Y₀ t.u t.v +
  46*K₀ t.v t.v +
  4*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  4*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  10*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  16*X₀ t.v t.v +
  10*K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  6*X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  2*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  14*X₀ t.u t.v +
  36*K₀ t.u t.v +
  12*Y₀ d.r d.r +
  6*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  4*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  6*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  4*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  2*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  12*Y₀ t.u t.u +
  6*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  4*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  5*X₀ t.u t.u +
  60*K₀ t.u t.u +
  16*X₀ d.r d.r +
  72*K₀ d.r d.r
lemma get1 (t : Jet d) :
    DiatomicState.step false (bar d.r)=bar t.u ∧
    DiatomicState.step true (bar d.r)=bar t.v :=
  ⟨follow _ _ false (regOrd ..) t.ux,follow _ _ true (regOrd ..) t.vy⟩
lemma get2 (t : Jet d) :
    DiatomicState.run [false,false] (bar d.r)=bar ((4:ℤ) • t.xx) ∧
    DiatomicState.run [true,false] (bar d.r)=bar ((4:ℤ) • t.xy) ∧
    DiatomicState.run [false,true] (bar d.r)=bar ((4:ℤ) • t.yx) ∧
    DiatomicState.run [true,true] (bar d.r)=bar ((4:ℤ) • t.yy) := by
  simp only [DiatomicState.run,t.get1.1,t.get1.2]
  refine ⟨follow _ _ false (regOrd ..) ?_,follow _ _ false (regOrd ..) ?_,
    follow _ _ true (regOrd ..) ?_,follow _ _ true (regOrd ..) ?_⟩
  · intro z;rw [ls];exact t.a1 z
  · intro z;rw [ls];exact t.a2 z
  · intro z;rw [ls];exact t.b1 z
  · intro z;rw [ls];exact t.b2 z
lemma reading (h : 3≤a) (t : Jet d) :
    (t.total:res)=(d.L:res)^2*(DiatomicBatch.corner 7 m (a+5) 1 1 - DiatomicBatch.corner 7 m (a+3) 1 1) := by
  have hr : DiatomicState.run [] (bar d.r)=bar d.r := rfl
  obtain ⟨hx,hy⟩:=t.get1
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  have eyyyyy : ((Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] true hyy hyy
  have exyyyy : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] true hyx hyy
  have eyyyy : ((K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] hyy hyy
  have exyyy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] hyx hyy
  have eyyy : ((Y₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,true,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] true hy hy
  have eyyxyy : ((X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,true,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] false hyy hyy
  have eyxyy : ((K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,false,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] hxy hyy
  have eyxxyy : ((X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,false,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] false hxy hyy
  have exxyy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) [false,false] [true,true] hxx hyy
  have exyy : ((Y₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] true hx hy
  have eyy : ((K₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,true] :=
    bridge (d:=d) t.v t.v [true] [true] hy hy
  have exyyxy : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] true hyx hxy
  have exxyxy : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] true hxx hxy
  have exyxy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] hyx hxy
  have eyxy : ((X₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,false,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] false hy hy
  have eyxxy : ((K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] hxy hxy
  have eyxxxy : ((X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true,false,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] false hxy hxy
  have exxxy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] hxx hxy
  have exxy : ((X₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] false hx hy
  have exy : ((K₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true] :=
    bridge (d:=d) t.u t.v [false] [true] hx hy
  have ey : ((Y₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [true] :=
    bridgeOdd (d:=d) d.r d.r [] [] true hr hr
  have exyyyx : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] true hyx hyx
  have exxyyx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] true hxx hyx
  have exyxyx : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,false,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] false hyx hyx
  have exxxyx : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,false,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] false hxx hyx
  have exxyx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] hxx hyx
  have exyx : ((Y₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,true,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] true hx hx
  have exxyxx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,true,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] true hxx hxx
  have exxxxx : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,false,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] false hxx hxx
  have exxx : ((X₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] false hx hx
  have exx : ((K₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false,false] :=
    bridge (d:=d) t.u t.u [false] [false] hx hx
  have ex : ((X₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [false] :=
    bridgeOdd (d:=d) d.r d.r [] [] false hr hr
  have e : ((K₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 7 m a [] :=
    bridge (d:=d) d.r d.r [] [] hr hr
  rw [DiatomicProbe.shift h,tableOK]
  simp only [total,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    eyyyyy, exyyyy, eyyyy, exyyy, eyyy, eyyxyy, eyxyy, eyxxyy, exxyy, exyy, eyy, exyyxy, exxyxy, exyxy, eyxy, eyxxy, eyxxxy, exxxy, exxy, exy, ey, exyyyx, exxyyx, exyxyx, exxxyx, exxyx, exyx, exxyxx, exxxxx, exxx, exx, ex, e]
  simp only [DiatomicProbe.mass,DiatomicProbe.terms,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  ring
end Jet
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Jet
open DiatomicProbe DiatomicBatch
local notation "res" => ZMod 256
variable {m a : ℕ} {d : Frame (order m a)}
lemma mute (h : 3≤a) (x : Z (order m a)) (w : List Bool) (hw : w.length=2)
    (he : DiatomicState.run w (bar d.r)=bar ((4:ℤ) • x)) (c : Bool) (z : Z (order m a)) :
    (2:ℤ) ∣ form (DiatomicRep.A c.toNat) x z := by
  have ha : 7+1≤2^a := le_trans (by decide : 7+1≤2^3) (Nat.pow_le_pow_right (by decide) h)
  have hd : (8:res) ∣ (form (DiatomicRep.A c.toNat) ((4:ℤ) • x) z:res) := by
    rw [castA _ _ _ (regOrd ..),←he]
    change (8:res) ∣ hpair (DiatomicState.run [c] _) _
    rw [←DiatomicState.run_append,pushRun (regOrd ..),linkR,DiatomicProbe.flip,hpair,
      Matrix.mulVec_smul,dotProduct_smul,←hpair,unitPair,smul_eq_mul]
    apply dvd_mul_of_dvd_right
    have hh:=obsDiv (w++[c]) ha (zeroI m a) rfl (bar z)
    rw [List.length_append,hw] at hh
    exact hh
  obtain ⟨b,hb⟩:=hd
  rw [ls] at hb
  have g : (256:ℤ) ∣ 4*form (DiatomicRep.A c.toNat) x z-8*(b.val:ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 256).mp ?_
    rw [Int.cast_sub,hb,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
  omega
def Gentle {n : ℕ} (x : Z n) := ∀ z, (2:ℤ) ∣ X₀ x z ∧ (2:ℤ) ∣ Y₀ x z
lemma allMute (t : Jet d) (h : 3≤a) :
    Gentle t.xx ∧ Gentle t.xy ∧ Gentle t.yx ∧ Gentle t.yy := by
  obtain ⟨r,s,u,v⟩:=t.get2
  exact ⟨fun z=>⟨mute h _ _ rfl r false z,mute h _ _ rfl r true z⟩,
    fun z=>⟨mute h _ _ rfl s false z,mute h _ _ rfl s true z⟩,
    fun z=>⟨mute h _ _ rfl u false z,mute h _ _ rfl u true z⟩,
    fun z=>⟨mute h _ _ rfl v false z,mute h _ _ rfl v true z⟩⟩
end Jet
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Jet
variable {d : Frame n} (t : Jet d)
lemma shift2 (x z : Z n) :
    form (DiatomicRep.A 2) x z=2*K₀ x z-X₀ x z-Y₀ x z := by
  unfold DiatomicRep.A DiatomicRep.B
  rw [eval,eval,eval,eval,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.add_zero,←mul_assoc,←sub_mul]
  rw [←ev2]
  ring
lemma waveExact (i : ℕ) (h : i+1 < n) :
    (16:ℤ) ∣ ev b t.waveX i + ev b t.waveY i + ev b t.waveY (i+1) := by
  have u (j : ℕ) (g : j < n) :
      (64:ℤ) ∣ ev s d.r j-2*ev b d.U j-4*ev b t.p j := by
    have a:=t.pu (Pi.single (⟨j,g⟩ : Fin n) 1)
    unfold DiatomicRep.A DiatomicRep.B at a
    rw [atUnit,atUnit,atUnit,Nat.add_zero] at a
    exact a
  have v (j : ℕ) (g : j < n) :
      (64:ℤ) ∣ ev s d.r (j+1)-2*ev b d.V j-4*ev b t.q j := by
    have a:=t.qv (Pi.single (⟨j,g⟩ : Fin n) 1)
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
  have m:=congrArg (fun z=>ev DiatomicRep.b z i) t.hw
  have o:=congrArg (fun z=>ev DiatomicRep.b z (i+1)) t.hw
  obtain ⟨k1,k2⟩:=t.adj DiatomicRep.b i (by omega)
  cases e:d.α <;> simp only [Lift.waveX,Lift.waveY,Frame.U,Frame.V,aa,e,Bool.false_eq_true,if_true,if_false,
    el,es,en,one_mul,zero_mul,Nat.add_assoc,Nat.reduceAdd] at a b c m o ⊢ <;> omega
lemma wavePair :
    ∃ i j, t.FreqPair t.zeroRow t.oneRow i j := by
  apply t.recover (row t.waveX t.waveY)
  · intro z
    unfold Lift.zeroRow DiatomicRep.A
    rw [eval,eval,eval]
    simp only [Lift.zeroRow,DiatomicRep.A,eval,row,add_mul,Finset.sum_add_distrib,Nat.add_zero]
  · intro z
    have e:=shift2 t.waveY z
    unfold Lift.oneRow
    rw [show Y₀ t.waveX z-X₀ t.waveY z+2*K₀ t.waveY z =
      Y₀ t.waveX z+Y₀ t.waveY z+form (DiatomicRep.A 2) t.waveY z by rw [e];ring]
    unfold DiatomicRep.A
    rw [eval,eval,eval]
    simp only [DiatomicRep.A,eval,row,add_mul,Finset.sum_add_distrib,Nat.add_assoc,Nat.reduceAdd]
  · intro i hi
    rw [rowSum]
    exact dvd_mul_of_dvd_right (t.waveExact i hi) _
  · exact t.init.1
  · exact t.init.2
def aux0 (x y z : Z n) := X₀ y z-Y₀ x z
def aux1 (x y z : Z n) := Y₀ y z-2*K₀ x z+X₀ x z+Y₀ x z
lemma passive (hn : 0<n) (x : Z n) (hx : Gentle x) :
    (2:ℤ) ∣ ev s x 0 ∧ (2:ℤ) ∣ ev s x 1 := by
  obtain ⟨u,v⟩:=hx (Pi.single (⟨0,hn⟩:Fin n) 1)
  unfold DiatomicRep.A at u v
  rw [atUnit] at u v
  exact ⟨u,v⟩
lemma auxPair (u x y : Z n) (hx : Gentle x) (hy : Gentle y)
    (h₀ : ∀ z, (256:ℤ) ∣ X₀ u z-4*K₀ x z)
    (h₁ : ∀ z, (256:ℤ) ∣ Y₀ u z-4*K₀ y z) :
    ∃ i j, t.FreqPair (aux0 x y) (aux1 x y) i j := by
  obtain ⟨x0,x1⟩:=passive d.hn x hx
  obtain ⟨y0,y1⟩:=passive d.hn y hy
  apply t.recover (fun i=>ev s y i - ev s x (i+1))
  · intro z
    unfold aux0 DiatomicRep.A
    rw [eval,eval]
    simp only [aux0,DiatomicRep.A,eval,sub_mul,Finset.sum_sub_distrib,Nat.add_zero]
  · intro z
    rw [aux1,show Y₀ y z-2*K₀ x z+X₀ x z+Y₀ x z=Y₀ y z-form (DiatomicRep.A 2) x z by rw [shift2];ring]
    unfold DiatomicRep.A
    rw [eval,eval]
    simp only [DiatomicRep.A,eval,sub_mul,Finset.sum_sub_distrib,Nat.add_assoc,Nat.reduceAdd]
  · intro i hi
    have e:=h₀ (Pi.single (⟨i+1,hi⟩:Fin n) 1)
    have f:=h₁ (Pi.single (⟨i,by omega⟩:Fin n) 1)
    unfold DiatomicRep.A DiatomicRep.B at e f
    rw [atUnit,atUnit] at e f
    have g:=ev2 y i
    have k:=ev2 x (i+1)
    simp only [Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at e f g k ⊢
    omega
  · exact dvd_sub y0 x1
  · have h:=ev2 x 0
    change (2:ℤ) ∣ ev s y 1-ev s x 2
    norm_num only [Nat.reduceAdd] at h
    exact dvd_sub y1 (by omega)
end Jet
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
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Jet
variable {d : Frame n} (t : Jet d)
def Initial (z : Z n) (e f : ℤ) :=
  (2:ℤ) ∣ ev s z 0-e ∧ (2:ℤ) ∣ ev s z 1-f
lemma diag {z : Z n} {e f : ℤ} (hz : Initial z e f) :
    (2:ℤ) ∣ K₀ z z-(e+f) := by
  have x:=par z
  have y:=ev2 z 0
  norm_num only [Nat.reduceAdd] at y
  obtain ⟨h₁,h₂⟩:=hz
  omega
lemma initW (t : Jet d) : Initial t.w (aa d) 1 := t.wt
lemma initP (t : Jet d) : Initial t.p 1 (bb d) := ⟨t.moments.1,t.moments.2.1⟩
lemma initQ (t : Jet d) : Initial t.q 1 (bb d) := t.moments.2.2
lemma init0 (hn : 0<n) {z : Z n} (hz : Gentle z) : Initial z 0 0 := by
  simpa only [Initial,sub_zero] using passive hn z hz
lemma initF (d : Frame n) (j : ℕ) (hj : j≤3) : Initial (d.f j) 0 0 :=
  init0 d.hn (fun z=>⟨d.sx j hj z,d.sy j hj z⟩)
def lo0 (d : Frame n) (p q : ℤ) := aa d*p + bb d*q
def lo1 (d : Frame n) (p q : ℤ) := bb d*p+q
lemma leading {z : Z n} {e f : ℤ} (hz : Initial z e f) (t : Jet d) :
    (4:ℤ) ∣ t.f0 z-2*lo0 d e f ∧ (4:ℤ) ∣ t.f1 z-2*lo1 d e f := by
  obtain ⟨p,q⟩:=hz
  have P:=d.p z
  have Q:=d.q z
  unfold f0 f1
  rw [t.hw]
  cases h:d.α <;>
    simp only [Lift.u,Lift.v,Frame.U,Frame.V,h,if_true,if_false,Bool.false_eq_true,left,ls,
      lo0,lo1,aa,bb,zero_mul,one_mul] <;> omega
variable {g h : Z n → ℤ} {i j : ℤ}
lemma probe {t : Jet d} {z : Z n} {e f : ℤ} (hw : t.FreqPair g h i j)
    (hz : Initial z e f) :
    (4:ℤ) ∣ g z-2*i*lo0 d e f-2*j*lo1 d e f ∧
    (4:ℤ) ∣ h z-2*i*lo1 d e f+2*j*(lo0 d e f+lo1 d e f) := by
  obtain ⟨a,b⟩:=leading hz t
  have ai:=dvd_mul_of_dvd_right a i
  have aj:=dvd_mul_of_dvd_right a j
  have bi:=dvd_mul_of_dvd_right b i
  have bj:=dvd_mul_of_dvd_right b j
  obtain ⟨x,y⟩:=hw z
  simp only [mul_sub,mul_add,mul_left_comm i (2:ℤ),mul_left_comm j (2:ℤ),mul_assoc (2:ℤ)] at ai aj bi bj x y ⊢
  omega
lemma approx {t : Jet d} (hw : t.FreqPair g h i j) (I J : ℤ)
    (hi : (2:ℤ)∣i-I) (hj : (2:ℤ)∣j-J) (z : Z n) (k : ℤ)
    (a : (k:ℤ) ∣ t.f0 z) (b : (k:ℤ) ∣ t.f1 z) (c : 2*k ∣ 16) :
    (2*k:ℤ) ∣ g z-I*t.f0 z-J*t.f1 z ∧
    (2*k:ℤ) ∣ h z-I*t.f1 z+J*(t.f0 z+t.f1 z) := by
  obtain ⟨x,y⟩:=hw z
  constructor
  · have hh:=dvd_add (dvd_add (dvd_trans c x) (mul_dvd_mul hi a)) (mul_dvd_mul hj b)
    rw [show g z-I*t.f0 z-J*t.f1 z = (g z-i*t.f0 z-j*t.f1 z)+(i-I)*t.f0 z+(j-J)*t.f1 z by ring]
    exact hh
  · have hh:=dvd_sub (dvd_add (dvd_trans c y) (mul_dvd_mul hi b)) (mul_dvd_mul hj (dvd_add a b))
    rw [show h z-I*t.f1 z+J*(t.f0 z+t.f1 z) = (h z-i*t.f1 z+j*(t.f0 z+t.f1 z))+(i-I)*t.f1 z-(j-J)*(t.f0 z+t.f1 z) by ring]
    exact hh
lemma weak {t : Jet d} (hw : t.FreqPair g h i j) (I J : ℤ)
    (hi : (2:ℤ)∣i-I) (hj : (2:ℤ)∣j-J) (z : Z n) :
    (4:ℤ) ∣ g z-I*t.f0 z-J*t.f1 z ∧
    (4:ℤ) ∣ h z-I*t.f1 z+J*(t.f0 z+t.f1 z) := by
  obtain ⟨e,f,_⟩:=t.us z
  exact approx hw I J hi hj z 2 (dvd_sub e (dvd_mul_right _ _)) f (by decide)
lemma strong {t : Jet d} (hw : t.FreqPair g h i j) (I J : ℤ)
    (hi : (2:ℤ)∣i-I) (hj : (2:ℤ)∣j-J) {z : Z n} (hz : Initial z 0 0) :
    (8:ℤ) ∣ g z-I*t.f0 z-J*t.f1 z ∧
    (8:ℤ) ∣ h z-I*t.f1 z+J*(t.f0 z+t.f1 z) := by
  have e:=leading hz t
  simp only [lo0,lo1,mul_zero,add_zero,sub_zero] at e
  exact approx hw I J hi hj z 4 e.1 e.2 (by decide)
end Jet
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_periodic_coefficients {n : ℕ} (d : DiatomicRay.Frame n) (ha : DiatomicCube.Aligned d) :
    ∃ l : DiatomicCube.Lift d, ∃ i j : ℤ, ∀ z,
      let K := DiatomicRep.form (DiatomicRep.B 0) (n:=n)
      let f := K l.u z-2*K d.r z
      let g := K l.v z
      (16:ℤ) ∣ l.zeroRow z-i*f-j*g ∧ (16:ℤ) ∣ l.oneRow z-i*g+j*(f+g) := by
  obtain ⟨t⟩:=DiatomicCube.fill d ha
  obtain ⟨i,j,h⟩:=t.wavePair
  exact ⟨t.toLift,i,j,h⟩
