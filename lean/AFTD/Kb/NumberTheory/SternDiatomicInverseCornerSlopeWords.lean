import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerFourthDifference
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicHankelBinaryWindows
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta

/-!
# stern_diatomic_inverse_corner_slope_words

Topic: elementary_number_theory   Node: 2bf88397d282

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Lower diagonal of the inverse corner under quadrupling.

For any natural m and a ≥ 3, the difference between the lower diagonal entries of DiatomicBatch.corner 7 m at exponents a+5 and a+3 modulo 256 is a linear combination of the moments DiatomicBatch.moment 7 m a indexed by the 33 words and natural coefficients displayed in the statement. All words have length at most five.
-/

namespace DiatomicProbe
open DiatomicSlots
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
abbrev Small := ZMod 256
def red : DiatomicSlots.R →+* Small := ZMod.castHom (by decide : 256 ∣ 512) _
variable {n : ℕ}

def see (i : Fin n) : ℕ → Obs → V 7 n → Small
  | 0, _, _ => 0
  | d+1, p, x => red (p []) * x i +
    see i d (fun t=>p (false::t)) (step false x) +
    see i d (fun t=>p (true::t)) (step true x)

lemma addP (i : Fin n) (d : ℕ) (p q : Obs) (x : V 7 n) :
    see i d (p+q) x=see i d p x+see i d q x := by
  induction d generalizing p q x with
  | zero => simp [see]
  | succ d ih =>
    simp only [see]
    simp only [Pi.add_apply,map_add,add_mul]
    rw [←Pi.add_def (fun t=>p (false::t)) (fun t=>q (false::t)),
      ←Pi.add_def (fun t=>p (true::t)) (fun t=>q (true::t)),ih,ih]
    abel
lemma zeroP (i : Fin n) (d : ℕ) (x : V 7 n) : see i d 0 x=0 := by
  have e := addP i d 0 0 x
  rw [zero_add] at e
  exact (add_left_cancel (show see i d 0 x+0=see i d 0 x+see i d 0 x by simpa only [add_zero] using e)).symm
lemma subP (i : Fin n) (d : ℕ) (p q : Obs) (x : V 7 n) :
    see i d (p-q) x=see i d p x-see i d q x := by
  rw [eq_sub_iff_add_eq,←addP,sub_add_cancel]
lemma addV (i : Fin n) (d : ℕ) (p : Obs) (x y : V 7 n) :
    see i d p (x+y)=see i d p x+see i d p y := by
  induction d generalizing p x y with
  | zero => simp [see]
  | succ d ih =>
    simp only [see]
    have a (b : Bool) : step b (x+y)=step b x+step b y := run_add [b] x y
    rw [a,a,ih,ih,Pi.add_apply,mul_add]
    abel
lemma zeroV (i : Fin n) (d : ℕ) (p : Obs) : see i d p 0=0 := by
  have e := addV i d p 0 0
  rw [zero_add] at e
  exact (add_left_cancel (show see i d p 0+0=see i d p 0+see i d p 0 by simpa only [add_zero] using e)).symm
lemma subV (i : Fin n) (d : ℕ) (p : Obs) (x y : V 7 n) :
    see i d p (x-y)=see i d p x-see i d p y := by
  rw [eq_sub_iff_add_eq,←addV,sub_add_cancel]
lemma dblV (i : Fin n) (d : ℕ) (p : Obs) (x : V 7 n) :
    see i d p ((2:DiatomicState.Z 7) • x)=see i d p x+see i d p x := by
  rw [two_smul,addV]
lemma seeUnit (i : Fin n) (d c : ℕ) (x : V 7 n) :
    see i (d+1) (unit c) x=red (value c 0)*x i := by
  rw [see]
  change red (value c 0)*x i + see i d 0 _ + see i d 0 _ = _
  rw [zeroP,zeroP,add_zero,add_zero]

lemma last (i : Fin n) (d : ℕ) (p : Obs) (x : V 7 n)
    (h : ∀ w : List Bool, w.length=d → run w x i=0) :
    see i (d+1) p x=see i d p x := by
  induction d generalizing x p with
  | zero =>
    have t : x i=0:=h [] rfl
    simp only [see,t,mul_zero,add_zero]
  | succ d ih =>
    conv_lhs => rw [see]
    conv_rhs => rw [see]
    rw [ih (fun t=>p (false::t)) (step false x) (fun w hw=>h (false::w) (by simp [hw])),
      ih (fun t=>p (true::t)) (step true x) (fun w hw=>h (true::w) (by simp [hw]))]

def Deep (i : Fin n) : Prop := ∀ (w : List Bool) (x : V 7 n), w.length=8 → run w x i=0
variable {i : Fin n}
lemma seeX (hi : Deep i) (p : Obs) (x : V 7 n) :
    see i 8 (X p) x=see i 8 p (step false x) := by
  rw [show 8=7+1 by decide,see]
  change red 0*x i + see i 7 p _ + see i 7 0 _ = _
  rw [map_zero,zero_mul,zero_add,zeroP,add_zero]
  exact (last _ _ _ _ (fun w hw=>hi (false::w) x (by simp [hw]))).symm
lemma seeY (hi : Deep i) (p : Obs) (x : V 7 n) :
    see i 8 (Y p) x=see i 8 p (step true x) := by
  rw [show 8=7+1 by decide,see]
  change red 0*x i + see i 7 0 _ + see i 7 p _ = _
  rw [map_zero,zero_mul,zero_add,zeroP,zero_add]
  exact (last _ _ _ _ (fun w hw=>hi (true::w) x (by simp [hw]))).symm

end
end DiatomicProbe
namespace DiatomicProbe
open DiatomicSlots
open DiatomicState Matrix DiatomicBatch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {n : ℕ} {i : Fin n}

def pairValue (i : Fin n) (p : Duo) (x : V 7 (2*n)) :=
  see i 8 (lft p) (DiatomicState.solve (l x)) + see i 8 (rgt p) (DiatomicState.solve (r x))

lemma reduceRow (hi : Deep i) (hn : Reg 7 n) (c s : ℕ) (p q : Duo) (x : V 7 (2*n)) :
    pairValue i (DiatomicSlots.solve c s p q) (K 7 (2*n) *ᵥ x) =
      red (value c 0) * l x i + red (value s 0) * r x i +
      pairValue i p (A 7 (2*n) 0 *ᵥ x) + pairValue i q (A 7 (2*n) 1 *ᵥ x) := by
  obtain ⟨f,g⟩:=rule c s p q
  have e:=congrArg (fun a=>see i 8 a (l x)) f
  have u:=congrArg (fun a=>see i 8 a (r x)) g
  obtain ⟨hl,hr⟩:=calcK hn x
  obtain ⟨ha,hb,hc,hd⟩:=calcA hn x
  simp only [pairValue,hl,hr,ha,hb,hc,hd,addV,subV,two_smul]
  simp only [DiatomicSlots.twice,addP,subP,seeX hi,seeY hi,show ∀ t : ℕ, ∀ y : V 7 n,
    see i 8 (unit t) y=red (value t 0)*y i from fun t y=> seeUnit i 7 t y] at e u
  linear_combination e+u

lemma blankVal (i : Fin n) (x : V 7 (2*n)) : pairValue i blank x=0 := by
  have h : lft blank=0 ∧ rgt blank=0 := by
    constructor <;> funext w <;> simp [lft,rgt,blank,DiatomicSlots.get,DiatomicSlots.read,proj,value,slot]
  rw [pairValue,h.1,h.2,zeroP,zeroP,zero_add]

lemma subValue (hi : Deep i) (hn : Reg 7 n) (hn' : Reg 7 (2*n))
    (k : ℕ) (p : Row) (x : V 7 (2*n)) :
    pairValue i (DiatomicSlots.sub k p) (K 7 (2*n) *ᵥ x)=see (ev i) k (get p) x := by
  induction k generalizing p x with
  | zero => rw [DiatomicSlots.sub,blankVal,see]
  | succ k ih =>
    rw [DiatomicSlots.sub,reduceRow hi hn,see]
    have t (b : Bool) (y : Row) :
        pairValue i (DiatomicSlots.sub k y) (A 7 (2*n) b.toNat *ᵥ x) =
        see (ev i) k (get y) (step b x) := by
      have r:=ih y (step b x)
      rw [step,hn'.mul] at r
      exact r
    have tf:=t false
    have tt:=t true
    simp only [Bool.toNat_false,Bool.toNat_true] at tf tt
    rw [tf,tt]
    have z : value 0 0=0:=by decide
    simp only [z,map_zero,zero_mul,add_zero]
    have g (b : Bool) : get (child b p) = fun t=>get p (b::t) := funext (childGet p b)
    rw [g,g]
    rfl

lemma moveFun (hi : Deep i) (hn : Reg 7 n) (hn' : Reg 7 (2*n))
    (k : ℕ) (p : Row) :
    see (ev i) k (get p) (DiatomicState.solve (unitV 7 (ev i))) =
    see i 8 (get (act k p)) (DiatomicState.solve (unitV 7 i)) := by
  have a : l (unitV 7 (ev i))=unitV 7 i := by
    funext u
    simp [l,unitV,ev]
  have b : r (unitV 7 (ev i))=0 := by
    funext u
    simp [r,unitV,ev,od]
  rw [←subValue hi hn hn',hn'.mul,pairValue,a,b,show DiatomicState.solve (0 : V 7 n)=0 from
    mulVec_zero _,zeroV,add_zero]
  rfl
end
end DiatomicProbe
namespace DiatomicProbe
open DiatomicSlots
open DiatomicState Matrix DiatomicBatch
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
variable {n : ℕ} {i : Fin n}

def iz (i : Fin n) (t : Bool) := if t then od i else ev i

lemma seedVal (hi : Deep i) (hn : Reg 7 n) (hn' : Reg 7 (2*n))
    (u v : Bool) :
    (K 7 (2*n))⁻¹ (iz i u) (iz i v)=
    see i 8 (get (seed u v)) (DiatomicState.solve (unitV 7 i)) := by
  let e:=unitV 7 (iz i v)
  let x:=DiatomicState.solve e
  have eq : (K 7 (2*n))⁻¹ (iz i u) (iz i v)=x (iz i u) := by
    have f : e=Pi.single (iz i v) 1 := by funext t;simp [e,unitV,Pi.single_apply]
    simp [x,f,DiatomicState.solve]
  rw [eq]
  have a:=reduceRow hi hn (if u then 0 else 1) (if u then 1 else 0) blank blank x
  have t : K 7 (2*n) *ᵥ x=e:=hn'.mul _
  have z : DiatomicState.solve (0 : V 7 n)=0 := mulVec_zero _
  have f : l e=(if v then 0 else unitV 7 i) ∧ r e=(if v then unitV 7 i else 0) := by
    cases v <;> constructor <;> funext t <;> simp [l,r,e,iz,unitV,od,ev]
  rw [t,blankVal,blankVal,pairValue,f.1,f.2] at a
  cases u <;> cases v <;>
    simp only [Bool.false_eq_true,if_true,if_false,z,zeroV,zero_add,add_zero,
      show value 0 0=0 by decide,show value 1 0=1 by decide,map_zero,map_one,zero_mul,one_mul] at a <;> exact a.symm

def obs (m a : ℕ) (p : Row) :=
  see (zeroI m a) 8 (get p) (DiatomicState.solve (unitV 7 (zeroI m a)))
variable {m a : ℕ}
lemma high (m : ℕ) (h : 3≤a) : Deep (zeroI m a) := by
  intro w x hw
  have hi : 7+1 ≤ 2^a := by
    have:=Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have e:=obsDiv w.reverse hi (zeroI m a) rfl x
  rw [List.reverse_reverse,List.length_reverse,hw,show (2:Small)^8=0 by decide,zero_dvd_iff] at e
  exact e
lemma regNext (m a : ℕ) : Reg 7 (2*order m a) := by
  rw [←nextOrd]
  exact regOrd ..
lemma rise (h : 3≤a) (p : Row) : obs m a (act 8 p) = obs m (a+1) p := by
  rw [obs,←moveFun (high m h) (regOrd ..) (regNext ..)]
  let atN := fun (n : ℕ) (hn : 0<n) => see (⟨0,hn⟩ : Fin n) 8 (get p)
    (DiatomicState.solve (unitV 7 (⟨0,hn⟩ : Fin n)))
  change _=atN (order m (a+1)) (by unfold order;positivity)
  simp only [nextOrd]
  rfl
lemma start (h : 3≤a) (u v : Bool) :
    obs m a (seed u v) = DiatomicBatch.corner 7 m a ⟨u.toNat,by cases u <;> decide⟩
      ⟨v.toNat,by cases v <;> decide⟩ := by
  rw [obs,←seedVal (high m h) (regOrd ..) (regNext ..)]
  let atN:=fun (n : ℕ) (hn : 2≤n) => (K 7 n)⁻¹ (⟨u.toNat,by cases u <;> simp <;> omega⟩ : Fin n)
    (⟨v.toNat,by cases v <;> simp <;> omega⟩ : Fin n)
  change _=atN (order m (a+1)) (by have : 0<2^(a+1)*(m+1):=by positivity
                                   unfold order;omega)
  simp only [nextOrd]
  cases u <;> cases v <;> rfl
lemma obsDelta (h : 3≤a) (p : Row) :
    obs m a (delta 8 p)=obs m (a+2) p-obs m a p := by
  have eq : get (delta 8 p)=get (act 8 (act 8 p))-get p := by
    funext w
    exact valMinus _ _ _ _ (posLt w)
  rw [obs,eq,subP]
  exact congrArg (fun y=>y-obs m a p) ((rise h (act 8 p)).trans (rise (by omega) p))
lemma riseN (h : 3≤a) (p : Row) (t : ℕ) :
    obs m a ((act 8)^[t] p)=obs m (a+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih,rise (by omega)]
    rfl

def slopeRow := (act 8)^[3] (delta 8 (seed true true))
lemma slopeObs (h : 3≤a) :
    DiatomicBatch.corner 7 m (a+5) 1 1 - DiatomicBatch.corner 7 m (a+3) 1 1 = obs m a slopeRow := by
  rw [slopeRow,riseN h,obsDelta (by omega),start (by omega),start (by omega)]
  rfl
end
end DiatomicProbe
namespace DiatomicProbe
open DiatomicSlots DiatomicState DiatomicBatch Matrix
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {n m a : ℕ}
def hpair (x y : V 7 n) : Small := x ⬝ᵥ (K 7 n *ᵥ y)
lemma flip (x y : V 7 n) : hpair x y=hpair y x := by
  have g : (K 7 n)ᵀ=K 7 n := by ext i j;simp [K,add_comm i.val j.val]
  rw [hpair,hpair,dotProduct_mulVec,←mulVec_transpose,g,dotProduct_comm]
lemma combine (hn : Reg 7 n) (c : Bool) (x y : V 7 n) :
    hpair (step c x) y=x ⬝ᵥ (A 7 n c.toNat *ᵥ y) := by
  have g : (A 7 n c.toNat)ᵀ=A 7 n c.toNat := by ext i j;simp [A,add_comm i.val j.val]
  rw [flip,hpair,step,hn.mul,dotProduct_mulVec,←mulVec_transpose,g,dotProduct_comm]
lemma moveStep (hn : Reg 7 n) (c : Bool) (x y : V 7 n) :
    hpair (step c x) y=hpair x (step c y) := by
  rw [combine hn,hpair,step,hn.mul]
lemma pushRun (hn : Reg 7 n) (w : List Bool) (x y : V 7 n) :
    hpair (run w x) y=hpair x (run w.reverse y) := by
  induction w generalizing x with
  | nil => rfl
  | cons c w ih =>
    rw [List.reverse_cons,run_append,run,ih,moveStep hn]
    rfl
def seedV (m a : ℕ) := DiatomicState.solve (unitV 7 (zeroI m a))
lemma unitPair (x : V 7 (order m a)) : hpair x (seedV m a)=x (zeroI m a) := by
  have e : unitV 7 (zeroI m a)=Pi.single (zeroI m a) 1 := by
    funext i;simp [unitV,Pi.single_apply]
  rw [hpair,seedV,(regOrd ..).mul,e,dotProduct_single,mul_one]
lemma revM (m a : ℕ) (w : List Bool) : moment 7 m a w.reverse=moment 7 m a w := by
  change run w.reverse.reverse (seedV m a) (zeroI m a) = run w.reverse (seedV m a) (zeroI m a)
  rw [List.reverse_reverse,←unitPair (run w (seedV m a)),pushRun (regOrd ..),flip,unitPair]
abbrev Table := List (List Bool × ℕ)
def mass (m a : ℕ) (T : Table) : Small :=
  (T.map fun p=> (p.2:Small)*moment 7 m a p.1).sum
def indexC (p : Row) (w : List Bool) := slot (p w.length) (pos w.reverse)
def tree (p : Row) : ℕ → List Bool → Table
  | 0,_ => []
  | d+1,w => (w,indexC p w)::(tree p d (false::w) ++ tree p d (true::w))
lemma unfoldTree (m a : ℕ) (p : Row) (d : ℕ) (w : List Bool) :
    mass m a (tree p d w) =
    see (zeroI m a) d (fun t=>DiatomicSlots.get p (w.reverse++t)) (run w.reverse (seedV m a)) := by
  induction d generalizing w with
  | zero => simp [mass,tree,see]
  | succ d ih =>
    rw [tree,see]
    have e (b : Bool) : mass m a (tree p d (b::w)) =
        see (zeroI m a) d (fun t=>DiatomicSlots.get p (w.reverse++b::t))
          (step b (run w.reverse (seedV m a))) := by
      rw [ih,List.reverse_cons,run_append]
      simp only [List.append_assoc,List.singleton_append]
      rfl
    have subT (t u : Table) : mass m a ((w,indexC p w)::(t++u)) =
        (indexC p w:Small)*moment 7 m a w + (mass m a t + mass m a u) := by
      simp only [mass,List.map_cons,List.sum_cons,List.map_append,List.sum_append]
    rw [subT,e,e,←add_assoc,List.append_nil]
    simp only [indexC,DiatomicSlots.get,DiatomicSlots.read,value,map_natCast,List.length_reverse]
    rfl
def cap (w : List Bool) := 2^(8-w.length)
lemma remM (h : 3≤a) (m : ℕ) (w : List Bool) (c : ℕ) :
    ((c % cap w : ℕ):Small)*moment 7 m a w=(c:Small)*moment 7 m a w := by
  have hh : 7+1 ≤ 2^a := le_trans (by decide : 7+1 ≤ 2^3) (Nat.pow_le_pow_right (by decide) h)
  have hv : (2:Small)^w.length ∣ moment 7 m a w:=obsDiv w hh _ rfl _
  have z : (cap w:Small)*moment 7 m a w=0 := by
    obtain ⟨t,ht⟩:=hv
    rw [ht,cap,Nat.cast_pow,Nat.cast_ofNat,←mul_assoc,←pow_add,
      show (2:Small)^(8-w.length+w.length)=0 from zeroPow 7 _ (by omega),zero_mul]
  have e:=congrArg (fun u:ℕ => (u:Small)*moment 7 m a w) (Nat.mod_add_div c (cap w))
  simpa only [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,mul_left_comm (cap w:Small) _ (moment 7 m a w),z,mul_zero,add_zero] using e
def put (w : List Bool) (c : ℕ) : Table → Table
  | [] => [(w,c)]
  | (u,b)::t => if w=u then (w,c+b)::t else (u,b)::put w c t
def wrap (p : List Bool × ℕ) (t : Table) :=
  let w:=p.1
  let c:=p.2 % cap w
  if c=0 then t else put (if w.reverse < w then w.reverse else w) c t
def pack (t : Table) := t.foldr wrap []
def cut (t : Table) := t.filterMap fun p=>
  if p.2 % cap p.1 = 0 then none else some (p.1,p.2 % cap p.1)
lemma mCons (w : List Bool) (b : ℕ) (t : Table) :
    mass m a ((w,b)::t)=(b:Small)*moment 7 m a w+mass m a t := rfl
lemma mPut (w : List Bool) (b : ℕ) (t : Table) :
    mass m a (put w b t)=(b:Small)*moment 7 m a w+mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨u,c⟩
    rw [put,mCons]
    split
    · subst u;rw [mCons,Nat.cast_add,add_mul,add_assoc]
    · rw [mCons,ih,add_left_comm]
lemma mPack (h : 3≤a) (m : ℕ) (t : Table) :
    mass m a (pack t)=mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨w,c⟩
    change mass m a (wrap (w,c) (pack t))=_
    rw [mCons,←remM h m w c]
    dsimp only [wrap]
    split
    · rename_i e
      rw [e,Nat.cast_zero,zero_mul,zero_add,ih]
    · rw [mPut,ih]
      split
      · rw [revM]
      · rfl
lemma mCut (h : 3≤a) (m : ℕ) (t : Table) :
    mass m a (cut t)=mass m a t := by
  induction t with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨w,c⟩
    rw [mCons,←remM h m w c]
    unfold cut at *
    by_cases e : c % cap w = 0 <;> simp only [List.filterMap_cons,e,if_true,if_false,Nat.cast_zero,zero_mul,zero_add,mCons,ih]
def rawT := cut (pack (tree slopeRow 8 []))
lemma shift (h : 3≤a) :
    DiatomicBatch.corner 7 m (a+5) 1 1 - DiatomicBatch.corner 7 m (a+3) 1 1 = mass m a rawT := by
  rw [slopeObs h,rawT,mCut h,mPack h,unfoldTree]
  rfl
end
end DiatomicProbe
namespace DiatomicProbe
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
def terms : Table := [
    ([true,true,true,true,true],6),
    ([false,true,true,true,true],4),
    ([true,true,true,true],4),
    ([false,true,true,true],14),
    ([true,true,true],21),
    ([true,true,false,true,true],4),
    ([true,false,true,true],2),
    ([true,false,false,true,true],4),
    ([false,false,true,true],12),
    ([false,true,true],18),
    ([true,true],46),
    ([false,true,true,false,true],4),
    ([false,false,true,false,true],4),
    ([false,true,false,true],10),
    ([true,false,true],16),
    ([true,false,false,true],10),
    ([true,false,false,false,true],6),
    ([false,false,false,true],2),
    ([false,false,true],14),
    ([false,true],36),
    ([true],12),
    ([false,true,true,true,false],6),
    ([false,false,true,true,false],4),
    ([false,true,false,true,false],6),
    ([false,false,false,true,false],4),
    ([false,false,true,false],2),
    ([false,true,false],12),
    ([false,false,true,false,false],6),
    ([false,false,false,false,false],4),
    ([false,false,false],5),
    ([false,false],60),
    ([false],16),
    ([],72)]
lemma tableOK : rawT = terms := by decide +kernel
end DiatomicProbe

theorem stern_diatomic_inverse_corner_slope_words (m a : ℕ) (ha : 3≤a) :
    let terms : List (List Bool × ℕ) := [
    ([true,true,true,true,true],6),
    ([false,true,true,true,true],4),
    ([true,true,true,true],4),
    ([false,true,true,true],14),
    ([true,true,true],21),
    ([true,true,false,true,true],4),
    ([true,false,true,true],2),
    ([true,false,false,true,true],4),
    ([false,false,true,true],12),
    ([false,true,true],18),
    ([true,true],46),
    ([false,true,true,false,true],4),
    ([false,false,true,false,true],4),
    ([false,true,false,true],10),
    ([true,false,true],16),
    ([true,false,false,true],10),
    ([true,false,false,false,true],6),
    ([false,false,false,true],2),
    ([false,false,true],14),
    ([false,true],36),
    ([true],12),
    ([false,true,true,true,false],6),
    ([false,false,true,true,false],4),
    ([false,true,false,true,false],6),
    ([false,false,false,true,false],4),
    ([false,false,true,false],2),
    ([false,true,false],12),
    ([false,false,true,false,false],6),
    ([false,false,false,false,false],4),
    ([false,false,false],5),
    ([false,false],60),
    ([false],16),
    ([],72)]
    DiatomicBatch.corner 7 m (a+5) 1 1 - DiatomicBatch.corner 7 m (a+3) 1 1 =
      (terms.map fun p=> (p.2:ZMod 256)*DiatomicBatch.moment 7 m a p.1).sum := by
  have g:=DiatomicProbe.shift (m:=m) ha
  rw [DiatomicProbe.tableOK] at g
  exact g
