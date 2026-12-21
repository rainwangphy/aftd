import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerCurvatureWords
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerPeriodicCoefficients
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.SternDiatomicPeriodicResponses
import AFTD.Kb.NumberTheory.SternDiatomicBinaryRegularDilation
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.Tcs.LuTraceHankelPrefix
import AFTD.Kb.NumberTheory.SternDiatomicFilteredSecondShift
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthDifference
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.NumberTheory.SternDiatomicDyadicLiftedEdges

/-!
# stern_diatomic_inverse_corner_third_responses

Topic: elementary_number_theory   Node: 052fe0a6ea26

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Second differences of the normalized shift-four Hankel determinant on quadrupling.

For m natural and a≥4, each aligned frame d of DiatomicBatch.order m a has a Raised lift t and a Tower v of divided third responses. Let D be the second difference of the inverse corner with spacing two at a+4, G its lower diagonal first difference and C its lower diagonal. Then the three integer pairing sums totalA, totalB, totalC are congruent modulo 512 to d.L squared times 2(D₀₀−16C(a+4)+G(a+2)−G(a+3)), 2(D₀₁+D₁₁), D₁₁, respectively.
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
lemma solve512 (n4 : n%4=0) (r U : Z n) (a : ℕ)
    (h : ∀ z, (4:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z) :
    ∃ p : Z n, ∀ z, (512:ℤ) ∣ form (DiatomicRep.A a) r z-2*K₀ U z-4*K₀ p z := by
  have f (i : Fin n) : (4:ℤ) ∣ ev s r (i.val+a)-2*ev b U i.val := by
    have t:=h (Pi.single i 1)
    unfold DiatomicRep.A DiatomicRep.B at t
    rw [atUnit,atUnit,Nat.add_zero] at t
    exact t
  choose y hy using f
  obtain ⟨c,e,he⟩:=((Int.prime_two.coprime_iff_not_dvd.mpr (oddD n4)).pow_left (m:=7)).symm
  change c*(full n).det+e*128=1 at he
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

structure Raised (d : Frame n) extends Jet d where
  ux9 : ∀ z, (512:ℤ) ∣ X₀ d.r z-K₀ toJet.u z
  vy9 : ∀ z, (512:ℤ) ∣ Y₀ d.r z-K₀ toJet.v z
  a19 : ∀ z, (512:ℤ) ∣ X₀ toJet.u z-4*K₀ xx z
  a29 : ∀ z, (512:ℤ) ∣ X₀ toJet.v z-4*K₀ xy z
  b19 : ∀ z, (512:ℤ) ∣ Y₀ toJet.u z-4*K₀ yx z
  b29 : ∀ z, (512:ℤ) ∣ Y₀ toJet.v z-4*K₀ yy z

lemma raiseJet (d : Frame n) (ha : Aligned d) : Nonempty (Raised d) := by
  obtain ⟨p,hp⟩:=solve512 d.hn4 d.r d.U 0 (fun z=>(d.responses z).1)
  obtain ⟨q,hq⟩:=solve512 d.hn4 d.r d.V 1 (fun z=>(d.responses z).2)
  obtain ⟨w,hw⟩:=d.rwit
  let l : Lift d:=⟨ha,p,q,w,hw,fun z=>dvd_trans (by decide : (64:ℤ)∣512) (hp z),
    fun z=>dvd_trans (by decide : (64:ℤ)∣512) (hq z)⟩
  have aux (x : Z n) (h : ℕ) (f : ∀ z, (4:ℤ) ∣ form (DiatomicRep.A h) x z) :
      ∃ u : Z n, ∀ z, (512:ℤ) ∣ form (DiatomicRep.A h) x z-4*K₀ u z := by
    simpa only [zl,mul_zero,sub_zero] using solve512 d.hn4 x 0 h (by simpa only [zl,mul_zero,sub_zero] using f)
  obtain ⟨xx,hxx⟩:=aux l.u 0 (fun z=>(l.us z).2.2.2.1)
  obtain ⟨xy,hxy⟩:=aux l.v 0 (fun z=>(l.us z).2.2.2.2.1)
  obtain ⟨yx,hyx⟩:=aux l.u 1 (fun z=>(l.us z).2.2.2.2.2.1)
  obtain ⟨yy,hyy⟩:=aux l.v 1 (fun z=>(l.us z).2.2.2.2.2.2.1)
  have Hx (z : Z n) : (512:ℤ) ∣ X₀ d.r z-K₀ l.u z := by
    simpa only [Lift.u,left,ls,←sub_add_eq_sub_sub] using hp z
  have Hy (z : Z n) : (512:ℤ) ∣ Y₀ d.r z-K₀ l.v z := by
    simpa only [Lift.v,left,ls,←sub_add_eq_sub_sub] using hq z
  have weaken {a : ℤ} (h : (512:ℤ) ∣ a) : (256:ℤ) ∣ a :=
    dvd_trans (by decide : (256:ℤ) ∣ 512) h
  exact ⟨⟨⟨l,xx,xy,yx,yy,fun z=>weaken (Hx z),fun z=>weaken (Hy z),
    fun z=>weaken (hxx z),fun z=>weaken (hxy z),fun z=>weaken (hyx z),fun z=>weaken (hyy z)⟩,
    Hx,Hy,hxx,hxy,hyx,hyy⟩⟩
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
namespace Raised
open DiatomicAccel DiatomicBatch
local notation "res" => ZMod 512
def bar (x : Z n) : DiatomicState.V 8 n := fun i=>(x i:res)
lemma castK (x y : Z n) : (K₀ x y:res)=hpair (bar x) (bar y) := by
  rw [kk,hpair]
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum,Int.cast_sum,Int.cast_mul,
    DiatomicState.K,Matrix.of_apply,full,hankel,bar,b,DiatomicLift.t,Int.cast_natCast,Nat.zero_add,Nat.add_zero]
lemma castA (x y : Z n) (c : Bool) (hn : DiatomicState.Reg 8 n) :
    (form (DiatomicRep.A c.toNat) x y:res)=hpair (DiatomicState.step c (bar x)) (bar y) := by
  rw [combine hn]
  simp only [DiatomicRep.form,DiatomicRep.A,DiatomicState.A,Matrix.of_apply,bar,s,DiatomicLift.s,
    Int.cast_sum,Int.cast_mul,Int.cast_natCast,dotProduct,Matrix.mulVec,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by ring
lemma detect (x y : DiatomicState.V 8 n) (h : ∀ z, hpair x (bar z)=hpair y (bar z))
    (hn : DiatomicState.Reg 8 n) : x=y := by
  apply hn.kinj
  funext i
  have hi : bar (Pi.single i 1 : Z n)=Pi.single i 1 := by funext j;simp [bar,Pi.single_apply]
  have e:=h (Pi.single i 1)
  rw [hi,DiatomicAccel.flip,DiatomicAccel.flip y,hpair,hpair,single_dotProduct,single_dotProduct,one_mul,one_mul] at e
  exact e
lemma follow (x y : Z n) (c : Bool) (hn : DiatomicState.Reg 8 n)
    (h : ∀ z, (512:ℤ) ∣ form (DiatomicRep.A c.toNat) x z-K₀ y z) :
    DiatomicState.step c (bar x)=bar y := by
  refine detect _ _ (fun z=>?_) hn
  rw [←castA x z c hn,←castK,←sub_eq_zero,←Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h z
variable {m a : ℕ}
lemma linkR (d : Frame (order m a)) : bar d.r = (d.L:res) • seedV m a := by
  refine detect _ _ (fun z=>?_) (regOrd ..)
  rw [←castK,d.kr,DiatomicAccel.flip, hpair, Matrix.mulVec_smul,dotProduct_smul,←hpair,unitPair,Int.cast_mul]
  simp [bar,atN,d.hn,zeroI]
lemma bridge {d : Frame (order m a)} (x y : Z (order m a)) (l r : List Bool)
    (hx : DiatomicState.run l (bar d.r)=bar x)
    (hy : DiatomicState.run r (bar d.r)=bar y) :
    (K₀ x y:res) = (d.L:res)^2 * DiatomicBatch.moment 8 m a (l++r.reverse) := by
  rw [castK,←hx,←hy,pushRun (regOrd ..),←DiatomicState.run_append,DiatomicAccel.flip,linkR,
    DiatomicState.run_scale,hpair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    ←hpair,unitPair,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  simp only [DiatomicBatch.moment,List.reverse_append,List.reverse_reverse,seedV]
lemma bridgeOdd {d : Frame (order m a)} (x y : Z (order m a)) (l r : List Bool) (c : Bool)
    (hx : DiatomicState.run l (bar d.r)=bar x)
    (hy : DiatomicState.run r (bar d.r)=bar y) :
    (form (DiatomicRep.A c.toNat) x y:res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a (l++c::r.reverse) := by
  rw [castA x y c (regOrd ..),←hx,←hy]
  change hpair (DiatomicState.run [c] _) _=_
  rw [←DiatomicState.run_append,pushRun (regOrd ..),←DiatomicState.run_append,DiatomicAccel.flip,linkR,
    DiatomicState.run_scale,hpair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
    ←hpair,unitPair,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  simp only [DiatomicBatch.moment,List.reverse_append,List.reverse_reverse,seedV,List.reverse_cons,
    List.reverse_nil,List.nil_append,List.append_assoc]
variable {d : Frame (order m a)}
lemma get1 (t : Raised d) :
    DiatomicState.step false (bar d.r)=bar t.u ∧
    DiatomicState.step true (bar d.r)=bar t.v :=
  ⟨follow _ _ false (regOrd ..) t.ux9,follow _ _ true (regOrd ..) t.vy9⟩
lemma get2 (t : Raised d) :
    DiatomicState.run [false,false] (bar d.r)=bar ((4:ℤ) • t.xx) ∧
    DiatomicState.run [true,false] (bar d.r)=bar ((4:ℤ) • t.xy) ∧
    DiatomicState.run [false,true] (bar d.r)=bar ((4:ℤ) • t.yx) ∧
    DiatomicState.run [true,true] (bar d.r)=bar ((4:ℤ) • t.yy) := by
  simp only [DiatomicState.run,t.get1.1,t.get1.2]
  refine ⟨follow _ _ false (regOrd ..) ?_,follow _ _ false (regOrd ..) ?_,
    follow _ _ true (regOrd ..) ?_,follow _ _ true (regOrd ..) ?_⟩
  · intro z;rw [ls];exact t.a19 z
  · intro z;rw [ls];exact t.a29 z
  · intro z;rw [ls];exact t.b19 z
  · intro z;rw [ls];exact t.b29 z
end Raised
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

open Jet (Gentle aux0 aux1)
variable {d : Frame n}

structure Tower (t : Raised d) where
  xxx : Z n
  xxy : Z n
  xyx : Z n
  xyy : Z n
  yxx : Z n
  yxy : Z n
  yyx : Z n
  yyy : Z n
  rxxx : ∀ z, (128:ℤ) ∣ X₀ t.xx z-2*K₀ xxx z
  rxxy : ∀ z, (128:ℤ) ∣ X₀ t.xy z-2*K₀ xxy z
  rxyx : ∀ z, (128:ℤ) ∣ X₀ t.yx z-2*K₀ xyx z
  rxyy : ∀ z, (128:ℤ) ∣ X₀ t.yy z-2*K₀ xyy z
  ryxx : ∀ z, (128:ℤ) ∣ Y₀ t.xx z-2*K₀ yxx z
  ryxy : ∀ z, (128:ℤ) ∣ Y₀ t.xy z-2*K₀ yxy z
  ryyx : ∀ z, (128:ℤ) ∣ Y₀ t.yx z-2*K₀ yyx z
  ryyy : ∀ z, (128:ℤ) ∣ Y₀ t.yy z-2*K₀ yyy z

lemma thirds (t : Raised d) (Ml : Gentle t.xx) (Mh : Gentle t.xy)
    (Mg : Gentle t.yx) (Mt : Gentle t.yy) : Nonempty (Tower t) := by
  have aux (x : Z n) (a : ℕ) (ha : ∀ z, (2:ℤ) ∣ form (DiatomicRep.A a) x z) :
      ∃ w : Z n, ∀ z, (128:ℤ) ∣ form (DiatomicRep.A a) x z-2*K₀ w z := by
    obtain ⟨w,hw⟩:=solve256 d.hn4 ((2:ℤ) • x) 0 a (fun z=>by
      rw [ls,zl,mul_zero,sub_zero]
      have:=ha z
      omega)
    refine ⟨w,fun z=>?_⟩
    have:=hw z
    rw [ls,zl,mul_zero,sub_zero] at this
    omega
  obtain ⟨xxx,hxxx⟩:=aux t.xx 0 (fun z=>(Ml z).1)
  obtain ⟨xxy,hxxy⟩:=aux t.xy 0 (fun z=>(Mh z).1)
  obtain ⟨xyx,hxyx⟩:=aux t.yx 0 (fun z=>(Mg z).1)
  obtain ⟨xyy,hxyy⟩:=aux t.yy 0 (fun z=>(Mt z).1)
  obtain ⟨yxx,hyxx⟩:=aux t.xx 1 (fun z=>(Ml z).2)
  obtain ⟨yxy,hyxy⟩:=aux t.xy 1 (fun z=>(Mh z).2)
  obtain ⟨yyx,hyyx⟩:=aux t.yx 1 (fun z=>(Mg z).2)
  obtain ⟨yyy,hyyy⟩:=aux t.yy 1 (fun z=>(Mt z).2)
  exact ⟨⟨xxx,xxy,xyx,xyy,yxx,yxy,yyx,yyy,hxxx,hxxy,hxyx,hxyy,hyxx,hyxy,hyyx,hyyy⟩⟩

lemma aux4 (t : Jet d) (u x y : Z n) (hx : Gentle x) (hy : Gentle y)
    (p : ∀ z, (128:ℤ) ∣ X₀ u z-2*K₀ x z) (q : ∀ z, (128:ℤ) ∣ Y₀ u z-2*K₀ y z)
    (z : Z n) (hz : Gentle z) : (4:ℤ) ∣ aux0 x y z ∧ (4:ℤ) ∣ aux1 x y z := by
  obtain ⟨i,j,h⟩:=t.auxPair ((2:ℤ) • u) x y hx hy
    (fun w=>by rw [ls];have:=p w;omega) (fun w=>by rw [ls];have:=q w;omega)
  simpa only [Jet.lo0,Jet.lo1,mul_zero,add_zero,sub_zero] using Jet.probe h (Jet.init0 d.hn hz)

namespace Tower
open DiatomicAccel DiatomicBatch Raised
local notation "res" => ZMod 512
variable {m a : ℕ} {d : Frame (order m a)} {t : Raised d} (v : Tower t)
lemma mute (h : 4≤a) (x : Z (order m a)) (w : List Bool) (hw : w.length=3)
    (he : DiatomicState.run w (bar d.r)=bar ((8:ℤ) • x)) (c : Bool) (z : Z (order m a)) :
    (2:ℤ) ∣ form (DiatomicRep.A c.toNat) x z := by
  have ha : 8+1≤2^a := le_trans (by decide : 8+1≤2^4) (Nat.pow_le_pow_right (by decide) h)
  have hd : (16:res) ∣ (form (DiatomicRep.A c.toNat) ((8:ℤ) • x) z:res) := by
    rw [castA _ _ _ (regOrd ..),←he]
    change (16:res) ∣ hpair (DiatomicState.run [c] _) _
    rw [←DiatomicState.run_append,pushRun (regOrd ..),linkR,DiatomicAccel.flip,hpair,
      Matrix.mulVec_smul,dotProduct_smul,←hpair,unitPair,smul_eq_mul]
    apply dvd_mul_of_dvd_right
    have hh:=obsDiv (w++[c]) ha (zeroI m a) rfl (bar z)
    rw [List.length_append,hw] at hh
    exact hh
  obtain ⟨b,hb⟩:=hd
  rw [ls] at hb
  have g : (512:ℤ) ∣ 8*form (DiatomicRep.A c.toNat) x z-16*(b.val:ℤ) := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 512).mp ?_
    rw [Int.cast_sub,hb,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val,sub_self]
  omega

lemma gxxx : DiatomicState.run [false,false,false] (bar d.r)=bar ((8:ℤ) • v.xxx) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step false (DiatomicState.run [false,false] (bar d.r))=_
  rw [hxx]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.rxxx z
  change (512:ℤ) ∣ 4*X₀ t.xx z-8*K₀ v.xxx z
  omega
lemma mxxx (h : 4≤a) : Gentle v.xxx :=
  fun z=>⟨mute h _ _ rfl v.gxxx false z,mute h _ _ rfl v.gxxx true z⟩

lemma gxxy : DiatomicState.run [true,false,false] (bar d.r)=bar ((8:ℤ) • v.xxy) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step false (DiatomicState.run [true,false] (bar d.r))=_
  rw [hxy]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.rxxy z
  change (512:ℤ) ∣ 4*X₀ t.xy z-8*K₀ v.xxy z
  omega
lemma mxxy (h : 4≤a) : Gentle v.xxy :=
  fun z=>⟨mute h _ _ rfl v.gxxy false z,mute h _ _ rfl v.gxxy true z⟩

lemma gxyx : DiatomicState.run [false,true,false] (bar d.r)=bar ((8:ℤ) • v.xyx) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step false (DiatomicState.run [false,true] (bar d.r))=_
  rw [hyx]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.rxyx z
  change (512:ℤ) ∣ 4*X₀ t.yx z-8*K₀ v.xyx z
  omega
lemma mxyx (h : 4≤a) : Gentle v.xyx :=
  fun z=>⟨mute h _ _ rfl v.gxyx false z,mute h _ _ rfl v.gxyx true z⟩

lemma gxyy : DiatomicState.run [true,true,false] (bar d.r)=bar ((8:ℤ) • v.xyy) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step false (DiatomicState.run [true,true] (bar d.r))=_
  rw [hyy]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.rxyy z
  change (512:ℤ) ∣ 4*X₀ t.yy z-8*K₀ v.xyy z
  omega
lemma mxyy (h : 4≤a) : Gentle v.xyy :=
  fun z=>⟨mute h _ _ rfl v.gxyy false z,mute h _ _ rfl v.gxyy true z⟩

lemma gyxx : DiatomicState.run [false,false,true] (bar d.r)=bar ((8:ℤ) • v.yxx) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step true (DiatomicState.run [false,false] (bar d.r))=_
  rw [hxx]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.ryxx z
  change (512:ℤ) ∣ 4*Y₀ t.xx z-8*K₀ v.yxx z
  omega
lemma myxx (h : 4≤a) : Gentle v.yxx :=
  fun z=>⟨mute h _ _ rfl v.gyxx false z,mute h _ _ rfl v.gyxx true z⟩

lemma gyxy : DiatomicState.run [true,false,true] (bar d.r)=bar ((8:ℤ) • v.yxy) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step true (DiatomicState.run [true,false] (bar d.r))=_
  rw [hxy]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.ryxy z
  change (512:ℤ) ∣ 4*Y₀ t.xy z-8*K₀ v.yxy z
  omega
lemma myxy (h : 4≤a) : Gentle v.yxy :=
  fun z=>⟨mute h _ _ rfl v.gyxy false z,mute h _ _ rfl v.gyxy true z⟩

lemma gyyx : DiatomicState.run [false,true,true] (bar d.r)=bar ((8:ℤ) • v.yyx) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step true (DiatomicState.run [false,true] (bar d.r))=_
  rw [hyx]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.ryyx z
  change (512:ℤ) ∣ 4*Y₀ t.yx z-8*K₀ v.yyx z
  omega
lemma myyx (h : 4≤a) : Gentle v.yyx :=
  fun z=>⟨mute h _ _ rfl v.gyyx false z,mute h _ _ rfl v.gyyx true z⟩

lemma gyyy : DiatomicState.run [true,true,true] (bar d.r)=bar ((8:ℤ) • v.yyy) := by
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  change DiatomicState.step true (DiatomicState.run [true,true] (bar d.r))=_
  rw [hyy]
  apply follow _ _ _ (regOrd ..)
  intro z
  rw [ls,ls]
  have e:=v.ryyy z
  change (512:ℤ) ∣ 4*Y₀ t.yy z-8*K₀ v.yyy z
  omega
lemma myyy (h : 4≤a) : Gentle v.yyy :=
  fun z=>⟨mute h _ _ rfl v.gyyy false z,mute h _ _ rfl v.gyyy true z⟩
end Tower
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Raised
open DiatomicAccel DiatomicBatch
local notation "res" => ZMod 512
variable {m a : ℕ} {d : Frame (order m a)}
def totalA {n : ℕ} {d : Frame n} (t : Raised d) :=
  16*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  8*Y₀ t.v t.v +
  16*K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  48*Y₀ t.u t.v +
  48*K₀ t.v t.v +
  16*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  16*X₀ t.v t.v +
  16*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  48*X₀ t.u t.v +
  96*Y₀ d.r d.r +
  16*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  16*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  16*Y₀ t.u t.u +
  24*X₀ t.u t.u +
  64*K₀ t.u t.u +
  128*X₀ d.r d.r +
  320*K₀ d.r d.r
lemma readA (h : 4≤a) (t : Raised d) :
    (totalA t:res)=(d.L:res)^2*(2*(bend m (a+4) 0 0-16*DiatomicBatch.corner 8 m (a+4) 1 1 +
      drift m (a+2) - drift m (a+3))) := by
  have hr : DiatomicState.run [] (bar d.r)=bar d.r := rfl
  obtain ⟨hx,hy⟩:=t.get1
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  have exyyy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] hyx hyy
  have eyyy : ((Y₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] true hy hy
  have eyxyy : ((K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] hxy hyy
  have exyy : ((Y₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] true hx hy
  have eyy : ((K₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true] :=
    bridge (d:=d) t.v t.v [true] [true] hy hy
  have exyxy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] hyx hxy
  have eyxy : ((X₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] false hy hy
  have exxxy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] hxx hxy
  have exxy : ((X₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] false hx hy
  have ey : ((Y₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true] :=
    bridgeOdd (d:=d) d.r d.r [] [] true hr hr
  have exyyx : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] hyx hyx
  have exxyx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] hxx hyx
  have exyx : ((Y₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] true hx hx
  have exxx : ((X₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] false hx hx
  have exx : ((K₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false] :=
    bridge (d:=d) t.u t.u [false] [false] hx hx
  have ex : ((X₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false] :=
    bridgeOdd (d:=d) d.r d.r [] [] false hr hr
  have e : ((K₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [] :=
    bridge (d:=d) d.r d.r [] [] hr hr
  rw [←DiatomicAccel.evalA h]
  simp only [totalA,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    exyyy, eyyy, eyxyy, exyy, eyy, exyxy, eyxy, exxxy, exxy, ey, exyyx, exxyx, exyx, exxx, exx, ex, e]
  simp only [DiatomicAccel.mass,DiatomicAccel.termsA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  ring
end Raised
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Raised
open DiatomicAccel DiatomicBatch
local notation "res" => ZMod 512
variable {m a : ℕ} {d : Frame (order m a)}
def totalB {n : ℕ} {d : Frame n} (t : Raised d) :=
  8*Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  8*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  24*K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  8*Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  8*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  48*Y₀ t.v t.v +
  12*X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  8*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  8*K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  8*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) +
  32*Y₀ t.u t.v +
  64*K₀ t.v t.v +
  4*Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  8*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  24*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  48*X₀ t.v t.v +
  8*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  12*X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  8*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  16*X₀ t.u t.v +
  96*K₀ t.u t.v +
  128*Y₀ d.r d.r +
  4*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  8*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  8*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  8*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  24*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  32*Y₀ t.u t.u +
  8*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  12*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  8*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  16*X₀ t.u t.u +
  32*K₀ t.u t.u +
  256*K₀ d.r d.r
lemma readB (h : 4≤a) (t : Raised d) :
    (totalB t:res)=(d.L:res)^2*(2*(bend m (a+4) 0 1+bend m (a+4) 1 1)) := by
  have hr : DiatomicState.run [] (bar d.r)=bar d.r := rfl
  obtain ⟨hx,hy⟩:=t.get1
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  have eyyyyy : ((Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] true hyy hyy
  have exyyyy : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] true hyx hyy
  have eyyyy : ((K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] hyy hyy
  have eyxyyy : ((Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] true hxy hyy
  have exyyy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] hyx hyy
  have eyyy : ((Y₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] true hy hy
  have eyyxyy : ((X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] false hyy hyy
  have exyxyy : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] false hyx hyy
  have eyxyy : ((K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] hxy hyy
  have exxxyy : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) [false,false] [true,true] false hxx hyy
  have exyy : ((Y₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] true hx hy
  have eyy : ((K₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true] :=
    bridge (d:=d) t.v t.v [true] [true] hy hy
  have eyxyxy : ((Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] true hxy hxy
  have exxyxy : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] true hxx hxy
  have exyxy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] hyx hxy
  have eyxy : ((X₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] false hy hy
  have exyxxy : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] false hyx hxy
  have eyxxxy : ((X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] false hxy hxy
  have exxxy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] hxx hxy
  have exxy : ((X₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] false hx hy
  have exy : ((K₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true] :=
    bridge (d:=d) t.u t.v [false] [true] hx hy
  have ey : ((Y₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true] :=
    bridgeOdd (d:=d) d.r d.r [] [] true hr hr
  have exyyyx : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] true hyx hyx
  have exxyyx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] true hxx hyx
  have exyxyx : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] false hyx hyx
  have exxxyx : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] false hxx hyx
  have exxyx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] hxx hyx
  have exyx : ((Y₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] true hx hx
  have exxyxx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] true hxx hxx
  have exxxxx : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] false hxx hxx
  have exxxx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] hxx hxx
  have exxx : ((X₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] false hx hx
  have exx : ((K₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false] :=
    bridge (d:=d) t.u t.u [false] [false] hx hx
  have e : ((K₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [] :=
    bridge (d:=d) d.r d.r [] [] hr hr
  rw [←DiatomicAccel.evalB h]
  simp only [totalB,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    eyyyyy, exyyyy, eyyyy, eyxyyy, exyyy, eyyy, eyyxyy, exyxyy, eyxyy, exxxyy, exyy, eyy, eyxyxy, exxyxy, exyxy, eyxy, exyxxy, eyxxxy, exxxy, exxy, exy, ey, exyyyx, exxyyx, exyxyx, exxxyx, exxyx, exyx, exxyxx, exxxxx, exxxx, exxx, exx, e]
  simp only [DiatomicAccel.mass,DiatomicAccel.termsB,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  ring
end Raised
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
set_option maxHeartbeats 6600000
set_option maxRecDepth 5200
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Raised
open DiatomicAccel DiatomicBatch
local notation "res" => ZMod 512
variable {m a : ℕ} {d : Frame (order m a)}
def totalC {n : ℕ} {d : Frame n} {t : Raised d} (v : Tower t) :=
  2*Y₀ ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy) +
  6*K₀ ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy) +
  2*K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyy) +
  1*Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  2*K₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yyy) +
  6*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  2*K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  6*K₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.yyy) +
  2*K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyy) +
  4*Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  6*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yyy) +
  14*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) +
  28*Y₀ t.v t.v +
  4*K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.xyy) +
  3*X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) +
  6*K₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.xyy) +
  2*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyy) +
  12*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) +
  4*K₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy) +
  6*K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyy) +
  6*X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) +
  2*X₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy) +
  2*K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xyy) +
  4*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyy) +
  14*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) +
  8*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) +
  88*K₀ t.v t.v +
  2*Y₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy) +
  6*K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yxy) +
  2*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxy) +
  6*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  2*X₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy) +
  1*Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  2*K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.yxy) +
  2*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxy) +
  28*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  56*X₀ t.v t.v +
  6*K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.xxy) +
  2*Y₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy) +
  4*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xxy) +
  2*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) +
  22*K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  2*K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xxy) +
  14*X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) +
  2*K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy) +
  2*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxy) +
  10*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  4*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) +
  24*X₀ t.u t.v +
  32*K₀ t.u t.v +
  64*Y₀ d.r d.r +
  6*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yyx) +
  10*Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  2*X₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyx) +
  6*K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyx) +
  6*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  4*K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  2*Y₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx) +
  2*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyx) +
  7*X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) +
  2*X₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx) +
  2*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyx) +
  24*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) +
  36*Y₀ t.u t.u +
  2*Y₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx) +
  2*K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx) +
  2*K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxx) +
  5*Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  2*X₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxx) +
  11*X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  6*K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) +
  8*X₀ t.u t.u +
  24*K₀ t.u t.u +
  144*X₀ d.r d.r +
  384*K₀ d.r d.r
lemma readC (h : 4≤a) {t : Raised d} (v : Tower t) :
    (totalC v:res)=(d.L:res)^2*(bend m (a+4) 1 1) := by
  have hr : DiatomicState.run [] (bar d.r)=bar d.r := rfl
  obtain ⟨hx,hy⟩:=t.get1
  obtain ⟨hxx,hxy,hyx,hyy⟩:=t.get2
  have eyyyyyyy : ((Y₀ ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true,true,true,true] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy) [true,true,true] [true,true,true] true v.gyyy v.gyyy
  have eyyyyyy : ((K₀ ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yyy) ((8:ℤ) • v.yyy) [true,true,true] [true,true,true] v.gyyy v.gyyy
  have exyyyyy : ((K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyy) [false,true,true] [true,true,true] v.gyyx v.gyyy
  have eyyyyy : ((Y₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] true hyy hyy
  have eyxyyyy : ((K₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yxy) ((8:ℤ) • v.yyy) [true,false,true] [true,true,true] v.gyxy v.gyyy
  have exyyyy : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] true hyx hyy
  have eyyyy : ((K₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] hyy hyy
  have eyyxyyy : ((K₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,false,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xyy) ((8:ℤ) • v.yyy) [true,true,false] [true,true,true] v.gxyy v.gyyy
  have exyxyyy : ((K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyy) [false,true,false] [true,true,true] v.gxyx v.gyyy
  have eyxyyy : ((Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] true hxy hyy
  have exxxyyy : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.yyy) [false,false,false] [true,true,true] v.gxxx v.gyyy
  have exxyyy : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) [false,false] [true,true] true hxx hyy
  have eyyy : ((Y₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] true hy hy
  have exyyxyy : ((K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yyx) ((8:ℤ) • v.xyy) [false,true,true] [true,true,false] v.gyyx v.gxyy
  have eyyxyy : ((X₀ ((4:ℤ) • t.yy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yy) ((4:ℤ) • t.yy) [true,true] [true,true] false hyy hyy
  have eyxyxyy : ((K₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yxy) ((8:ℤ) • v.xyy) [true,false,true] [true,true,false] v.gyxy v.gxyy
  have exxyxyy : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyy) [false,false,true] [true,true,false] v.gyxx v.gxyy
  have exyxyy : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yy) [false,true] [true,true] false hyx hyy
  have eyyxxyy : ((K₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,false,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy) [true,true,false] [true,true,false] v.gxyy v.gxyy
  have exyxxyy : ((K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyy) [false,true,false] [true,true,false] v.gxyx v.gxyy
  have eyxxyy : ((X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.yy) [true,false] [true,true] false hxy hyy
  have eyyxxxyy : ((X₀ ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true,false,false,false,true,true] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.xyy) ((8:ℤ) • v.xyy) [true,true,false] [true,true,false] false v.gxyy v.gxyy
  have eyxxxyy : ((K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxy) ((8:ℤ) • v.xyy) [true,false,false] [true,true,false] v.gxxy v.gxyy
  have exxxxyy : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,true,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyy) [false,false,false] [true,true,false] v.gxxx v.gxyy
  have exxxyy : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) [false,false] [true,true] false hxx hyy
  have exxyy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yy) [false,false] [true,true] hxx hyy
  have eyy : ((K₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,true] :=
    bridge (d:=d) t.v t.v [true] [true] hy hy
  have eyxyyyxy : ((Y₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,true,true,false,true] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy) [true,false,true] [true,false,true] true v.gyxy v.gyxy
  have exyyyxy : ((K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.yyx) ((8:ℤ) • v.yxy) [false,true,true] [true,false,true] v.gyyx v.gyxy
  have exxyyxy : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxy) [false,false,true] [true,false,true] v.gyxx v.gyxy
  have exyyxy : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] true hyx hxy
  have eyxyxyxy : ((X₀ ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,false,true,false,true] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.yxy) ((8:ℤ) • v.yxy) [true,false,true] [true,false,true] false v.gyxy v.gyxy
  have eyxyxy : ((Y₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] true hxy hxy
  have eyxxyxy : ((K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,true,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxy) ((8:ℤ) • v.yxy) [true,false,false] [true,false,true] v.gxxy v.gyxy
  have exxxyxy : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxy) [false,false,false] [true,false,true] v.gxxx v.gyxy
  have exyxy : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] hyx hxy
  have eyxy : ((X₀ t.v t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,true] :=
    bridgeOdd (d:=d) t.v t.v [true] [true] false hy hy
  have exyyxxy : ((K₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.yyx) ((8:ℤ) • v.xxy) [false,true,true] [true,false,false] v.gyyx v.gxxy
  have eyxxyxxy : ((Y₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,true,false,false,true] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy) [true,false,false] [true,false,false] true v.gxxy v.gxxy
  have exxyxxy : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.xxy) [false,false,true] [true,false,false] v.gyxx v.gxxy
  have exyxxy : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.xy) [false,true] [true,false] false hyx hxy
  have eyxxy : ((K₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] hxy hxy
  have exyxxxy : ((K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,false,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.xxy) [false,true,false] [true,false,false] v.gxyx v.gxxy
  have eyxxxy : ((X₀ ((4:ℤ) • t.xy) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xy) ((4:ℤ) • t.xy) [true,false] [true,false] false hxy hxy
  have eyxxxxy : ((K₀ ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true,false,false,false,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxy) ((8:ℤ) • v.xxy) [true,false,false] [true,false,false] v.gxxy v.gxxy
  have exxxxxy : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,false,true] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxy) [false,false,false] [true,false,false] v.gxxx v.gxxy
  have exxxxy : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,true] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] false hxx hxy
  have exxxy : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xy)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xy) [false,false] [true,false] hxx hxy
  have exxy : ((X₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true] :=
    bridgeOdd (d:=d) t.u t.v [false] [true] false hx hy
  have exy : ((K₀ t.u t.v):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true] :=
    bridge (d:=d) t.u t.v [false] [true] hx hy
  have ey : ((Y₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [true] :=
    bridgeOdd (d:=d) d.r d.r [] [] true hr hr
  have exxyyyx : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,true,false] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.yyx) [false,false,true] [false,true,true] v.gyxx v.gyyx
  have exyyyx : ((Y₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] true hyx hyx
  have exyyxyyx : ((X₀ ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false,true,true,false] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.yyx) ((8:ℤ) • v.yyx) [false,true,true] [false,true,true] false v.gyyx v.gyyx
  have exyxyyx : ((K₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,true,false] :=
    bridge (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.yyx) [false,true,false] [false,true,true] v.gxyx v.gyyx
  have exxyyx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] true hxx hyx
  have exyyx : ((K₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] hyx hyx
  have exyxyxyx : ((Y₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,false,true,false] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx) [false,true,false] [false,true,false] true v.gxyx v.gxyx
  have exxyxyx : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,true,false] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.xyx) [false,false,true] [false,true,false] v.gyxx v.gxyx
  have exyxyx : ((X₀ ((4:ℤ) • t.yx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,true,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.yx) ((4:ℤ) • t.yx) [false,true] [false,true] false hyx hyx
  have exyxxxyx : ((X₀ ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false,false,false,true,false] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.xyx) ((8:ℤ) • v.xyx) [false,true,false] [false,true,false] false v.gxyx v.gxyx
  have exxxxyx : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,true,false] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.xyx) [false,false,false] [false,true,false] v.gxxx v.gxyx
  have exxyx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.yx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.yx) [false,false] [false,true] hxx hyx
  have exyx : ((Y₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,true,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] true hx hx
  have exxyyyxx : ((Y₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,true,false,false] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx) [false,false,true] [false,false,true] true v.gyxx v.gyxx
  have exxyyxx : ((K₀ ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,true,false,false] :=
    bridge (d:=d) ((8:ℤ) • v.yxx) ((8:ℤ) • v.yxx) [false,false,true] [false,false,true] v.gyxx v.gyxx
  have exxxyxx : ((K₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,true,false,false] :=
    bridge (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.yxx) [false,false,false] [false,false,true] v.gxxx v.gyxx
  have exxyxx : ((Y₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,true,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] true hxx hxx
  have exxxxxxx : ((X₀ ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,false,false,false] :=
    bridgeOdd (d:=d) ((8:ℤ) • v.xxx) ((8:ℤ) • v.xxx) [false,false,false] [false,false,false] false v.gxxx v.gxxx
  have exxxxx : ((X₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false,false] :=
    bridgeOdd (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] false hxx hxx
  have exxxx : ((K₀ ((4:ℤ) • t.xx) ((4:ℤ) • t.xx)):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false,false] :=
    bridge (d:=d) ((4:ℤ) • t.xx) ((4:ℤ) • t.xx) [false,false] [false,false] hxx hxx
  have exxx : ((X₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false,false] :=
    bridgeOdd (d:=d) t.u t.u [false] [false] false hx hx
  have exx : ((K₀ t.u t.u):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false,false] :=
    bridge (d:=d) t.u t.u [false] [false] hx hx
  have ex : ((X₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [false] :=
    bridgeOdd (d:=d) d.r d.r [] [] false hr hr
  have e : ((K₀ d.r d.r):res)=(d.L:res)^2 * DiatomicBatch.moment 8 m a [] :=
    bridge (d:=d) d.r d.r [] [] hr hr
  rw [←DiatomicAccel.evalC h]
  simp only [totalC,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
    eyyyyyyy, eyyyyyy, exyyyyy, eyyyyy, eyxyyyy, exyyyy, eyyyy, eyyxyyy, exyxyyy, eyxyyy, exxxyyy, exxyyy, eyyy, exyyxyy, eyyxyy, eyxyxyy, exxyxyy, exyxyy, eyyxxyy, exyxxyy, eyxxyy, eyyxxxyy, eyxxxyy, exxxxyy, exxxyy, exxyy, eyy, eyxyyyxy, exyyyxy, exxyyxy, exyyxy, eyxyxyxy, eyxyxy, eyxxyxy, exxxyxy, exyxy, eyxy, exyyxxy, eyxxyxxy, exxyxxy, exyxxy, eyxxy, exyxxxy, eyxxxy, eyxxxxy, exxxxxy, exxxxy, exxxy, exxy, exy, ey, exxyyyx, exyyyx, exyyxyyx, exyxyyx, exxyyx, exyyx, exyxyxyx, exxyxyx, exyxyx, exyxxxyx, exxxxyx, exxyx, exyx, exxyyyxx, exxyyxx, exxxyxx, exxyxx, exxxxxxx, exxxxx, exxxx, exxx, exx, ex, e]
  simp only [DiatomicAccel.mass,DiatomicAccel.termsC,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.cast_ofNat,add_zero]
  ring
end Raised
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
set_option maxHeartbeats 14000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
variable {n : ℕ}
namespace Raised
open Jet
variable {d : Frame n}
set_option linter.unusedVariables false

lemma krZero (d : Frame n) (j : ℕ) (hj : 1≤j) (hu : j≤3) : K₀ d.r (d.f j)=0 := by
  rw [d.kr,d.f0 j hj hu,mul_zero]
lemma liftEq (c s : ℤ) {m z : ℤ} (h : m∣z) (hm : s*m=512) :
    (512:ℤ) ∣ c*z*s := by
  rw [←hm]
  obtain ⟨v,e⟩:=h
  exact ⟨c*v,by rw [e];ring⟩
lemma nullEq (c : ℤ) {x y : ℤ} (h : x=y) : (512:ℤ) ∣ c*(x-y) := by rw [h,sub_self,mul_zero];exact dvd_zero _

def pointX {t : Raised d} (v : Tower t) :=
  aa d • d.f 2 + (2:ℤ) • t.p + (2:ℤ) • t.q + t.yx +
    v.xxx + v.xxy + v.xyy + v.yxx + v.yxy + v.yyy
def pointY {t : Raised d} (v : Tower t) :=
  bb d • d.f 2 + (2:ℤ) • t.p + t.xx + t.xy + v.xxy + v.xyx
end Raised
end
end DiatomicCube

theorem stern_diatomic_inverse_corner_third_responses (m a : ℕ) (h : 4≤a)
    (d : DiatomicRay.Frame (DiatomicBatch.order m a)) (hd : DiatomicCube.Aligned d) :
    ∃ t : DiatomicCube.Raised d, ∃ v : DiatomicCube.Tower t,
      let D:=DiatomicAccel.bend m (a+4)
      let G:=DiatomicAccel.drift m
      let L:=(d.L:ZMod 512)^2
      (t.totalA:ZMod 512)=L*(2*(D 0 0-16*DiatomicBatch.corner 8 m (a+4) 1 1+
        G (a+2)-G (a+3))) ∧
      (t.totalB:ZMod 512)=L*(2*(D 0 1+D 1 1)) ∧
      (DiatomicCube.Raised.totalC v:ZMod 512)=L*D 1 1 := by
  obtain ⟨t⟩:=DiatomicCube.raiseJet d hd
  obtain ⟨l,p,q,r⟩:=t.toJet.allMute (show 3≤a by omega)
  obtain ⟨v⟩:=DiatomicCube.thirds t l p q r
  exact ⟨t,v,t.readA h,t.readB h,DiatomicCube.Raised.readC h v⟩
