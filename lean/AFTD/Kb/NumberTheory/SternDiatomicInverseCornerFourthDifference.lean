import AFTD.Prelude
import AFTD.Kb.NumberTheory.SternDiatomicInverseCornerDifferences
import AFTD.Kb.NumberTheory.SternDiatomicMomentDoubling
import AFTD.Kb.NumberTheory.SternDiatomicAdjugateWordDivisibility
import AFTD.Kb.NumberTheory.SternDiatomic
import AFTD.Kb.NumberTheory.SternDiatomicFilteredAutomatic
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_inverse_corner_fourth_difference

Topic: elementary_number_theory   Node: a42cac89340e

Provenance: helper lemma. OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Multiplier for the normalized shift-four half-filter determinant.

For natural m and exponent u take the leading two by two block C(u) of the inverse unshifted Hankel matrix of order 8(m+1) times 2^u, with entries modulo 512 on the floor of half the sum of three consecutive diatomic values. This is DiatomicBatch.corner 8 m u. At any natural exponent a at least eight form the fourth forward difference with spacing two in u. Its zero-based entries 00,01,11 are respectively divisible by 256,128,512.
-/

namespace DiatomicSlots
open Nat
set_option maxHeartbeats 900000
set_option maxRecDepth 3200
abbrev R := ZMod 512
def radix : ℕ := 2^20
def slot (x i : ℕ) := x / radix^i % radix
def value (x i : ℕ) : R := slot x i
def mask : ℕ → ℕ
  | 0 => 0
  | n+1 => 511 + radix * mask n
def trim (n x : ℕ) := x &&& mask n

lemma head (x : ℕ) : slot x 0 = x % radix := by simp [slot]
lemma tail (x i : ℕ) : slot x (i+1) = slot (x / radix) i := by
  simp only [slot,pow_succ',Nat.div_div_eq_div_mul]
lemma slotMask (n i : ℕ) : slot (mask n) i = if i<n then 511 else 0 := by
  induction n generalizing i with
  | zero => simp [mask,slot]
  | succ n ih =>
    cases i with
    | zero => rw [head,mask,Nat.add_mul_mod_self_left];simp [radix]
    | succ i =>
      rw [tail,mask,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        show 511/radix=0 by decide,zero_add,ih]
      simp
lemma slotTrim (n x i : ℕ) : slot (trim n x) i = if i<n then slot x i % 512 else 0 := by
  have e : slot (trim n x) i = slot x i &&& slot (mask n) i := by
    simp only [slot,trim,radix,←pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
  rw [e,slotMask]
  split
  · exact Nat.and_two_pow_sub_one_eq_mod _ 9
  · exact Nat.and_zero _
lemma fv (n x i : ℕ) (hi : i<n) : value (trim n x) i = value x i := by
  rw [value,slotTrim,if_pos hi,value]
  exact ZMod.natCast_mod _ _
lemma bound (n x i : ℕ) : slot (trim n x) i < 512 := by
  rw [slotTrim];split
  · exact Nat.mod_lt _ (by decide)
  · decide
lemma sumSlots (x y c i : ℕ) (hc : c ≤ 511)
    (hx : ∀ j, slot x j < 512) (hy : ∀ j, slot y j < 512) :
    slot (x+c*y) i = slot x i + c*slot y i := by
  induction i generalizing x y
  all_goals
    have small : x%radix+c*(y%radix)<radix := by
      have h:=hx 0
      rw [head] at h
      have g:=hy 0
      rw [head] at g
      have f:=Nat.mul_le_mul hc (show y%radix ≤ 511 by omega)
      unfold radix at h g f ⊢
      omega
    have eq : x+c*y=x%radix+c*(y%radix)+radix*(x/radix+c*(y/radix)) := by
      calc
        _ = (x % radix + radix * (x/radix))+c*(y%radix+radix*(y/radix)) := by
            rw [Nat.mod_add_div,Nat.mod_add_div]
        _ = _ := by ring
    first
    | rw [head,head,head,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
    | rename_i i ih
      rw [tail,tail,tail,eq,Nat.add_mul_div_left _ _ (by decide : 0<radix),
        Nat.div_eq_of_lt small,zero_add]
      exact ih _ _ (fun j=>by rw [←tail];exact hx _) (fun j=>by rw [←tail];exact hy _)
def linear (n c x y : ℕ) :=
  trim n (trim n x+c*trim n y)
lemma linVal (n c x y i : ℕ) (hi : i<n) (hc : c≤511) :
    value (linear n c x y) i=value x i+(c:R)*value y i := by
  rw [linear,fv _ _ _ hi]
  have s : value (trim n x+c*trim n y) i = value (trim n x) i + (c:R)*value (trim n y) i := by
    unfold value
    rw [sumSlots _ _ _ _ hc (bound n x) (bound n y),Nat.cast_add,Nat.cast_mul]
  rw [s,fv _ _ _ hi,fv _ _ _ hi]

def join (n x y : ℕ) := x % radix^n + radix^n*y
lemma lower (n x i : ℕ) (hi : i<n) : slot (x%radix^n) i = slot x i := by
  have d : radix^i*radix ∣ radix^n := by rw [←pow_succ];exact pow_dvd_pow _ hi
  rw [slot,slot,←Nat.mod_mul_right_div_self _ _ _,←Nat.mod_mul_right_div_self x,
    Nat.mod_mod_of_dvd _ d]
lemma cutLeft (n x y i : ℕ) (hi : i<n) : value (join n x y) i=value x i := by
  have h:=lower n (join n x y) i hi
  simp only [join,Nat.add_mul_mod_self_left,Nat.mod_mod] at h
  unfold value
  rw [join,←h,lower n x i hi]
lemma cutRight (n x y i : ℕ) : value (join n x y) (n+i)=value y i := by
  have h : join n x y/radix^n=y := by
    have p:0<radix^n:=pow_pos (by decide) _
    rw [join,Nat.add_mul_div_left _ _ p,Nat.div_eq_of_lt (Nat.mod_lt _ p),zero_add]
  unfold value slot
  rw [pow_add,←Nat.div_div_eq_div_mul,h]
end DiatomicSlots
namespace DiatomicSlots
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
abbrev Row := ℕ → ℕ
abbrev Duo := ℕ → ℕ × ℕ
def read (p : Row) (i j : ℕ) := value (p i) j
def proj (a : Duo) (b : Bool) : Row := fun d=>if b then (a d).2 else (a d).1
def child (b : Bool) (p : Row) : Row :=
  fun d=>if b then p (d+1)/radix^(2^d) else p (d+1)
def plus (n x y : ℕ) := linear n 1 x y
def minus (n x y : ℕ) := linear n 511 x y
def solve (c s : ℕ) (p q : Duo) : Duo
  | 0 => (minus 1 (linear 1 2 s (q 0).2) (plus 1 c c),trim 1 c)
  | d+1 =>
    let (a,b):=solve c s p q d
    let (u,v):=p d
    let (w,z):=q d
    let n:=2^d
    let i:=plus n (plus n u v) w
    let k:=plus n (plus n v w) z
    let left:=minus n i a
    let right:=minus n (minus n k a) b
    let y:=join n left right
    let t:=join n (plus n (minus n u z) b) left
    let m:=2*n
    (minus m (linear m 2 t (q (d+1)).2) (plus m y y),y)
def blank : Duo := fun _=>(0,0)
def sub : ℕ → Row → Duo
  | 0,_ => blank
  | k+1,p => solve (p 0) 0 (sub k (child false p)) (sub k (child true p))
def act (k : ℕ) (p : Row) := proj (sub k p) false
def seed (i j : Bool) := proj (solve (if i then 0 else 1) (if i then 1 else 0) blank blank) j
def delta (k : ℕ) (p : Row) := fun d=>minus (2^d) (act k (act k p) d) (p d)
def transfer (k t : ℕ) (i j : Bool) := (act k)^[t] ((delta k)^[4] (seed i j))
def check (k : ℕ) (p : Row) := (List.range k).all fun d =>
  trim (2^d) (2^(9-k+d)*trim (2^d) (p d)) % radix^(2^d) == 0
end DiatomicSlots
namespace DiatomicSlots
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000
def pos : List Bool → ℕ
  | [] => 0
  | b::w => if b then 2^w.length + pos w else pos w
lemma posLt (w : List Bool) : pos w < 2^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [pos,List.length_cons,pow_succ]
    split <;> omega
abbrev Obs := List Bool → R
def get (p : Row) : Obs := fun w=>read p w.length (pos w)
def lft (a : Duo) := get (proj a false)
def rgt (a : Duo) := get (proj a true)
def unit (a : ℕ) : Obs
  | [] => value a 0
  | _::_ => 0
def X (p : Obs) : Obs
  | false::w => p w
  | _ => 0
def Y (p : Obs) : Obs
  | true::w => p w
  | _ => 0
def twice (p : Obs) : Obs := p+p
lemma childGet (p : Row) (b : Bool) (w : List Bool) : get (child b p) w=get p (b::w) := by
  cases b
  · rfl
  simp only [get,read,child,pos,if_true,List.length_cons,value,slot,pow_add,Nat.div_div_eq_div_mul]

lemma valPlus (n x y i : ℕ) (hi : i<n) :
    value (plus n x y) i = value x i+value y i := by
  rw [plus,linVal _ _ _ _ i hi (by decide),Nat.cast_one,one_mul]
lemma valMinus (n x y i : ℕ) (hi : i<n) :
    value (minus n x y) i = value x i-value y i := by
  rw [minus,linVal _ _ _ _ i hi (by decide),show ((511:ℕ):R)= -1 by decide]
  ring
lemma valDbl (n x y i : ℕ) (hi : i<n) :
    value (linear n 2 x y) i = value x i+value y i+value y i := by
  rw [linVal _ _ _ _ i hi (by decide),Nat.cast_ofNat]
  ring
lemma rule (c s : ℕ) (p q : Duo) :
    let a:=lft (solve c s p q)
    let b:=rgt (solve c s p q)
    let u:=lft p
    let v:=rgt p
    let w:=lft q
    let z:=rgt q
    b=unit c+X (u+v+w-a)+Y (v+w+z-a-b) ∧
    a=unit s+X (u-z+b)+Y (u+v+w-a)+twice z-twice b := by
  dsimp only
  constructor <;> funext w
  all_goals
    cases w with
    | nil =>
      simp only [Pi.add_apply,Pi.sub_apply,unit,X,Y,twice,lft,rgt,get,read,proj,
        Bool.false_eq_true,if_false,if_true,List.length_nil,pos,solve,
        fv _ _ _ (by decide : 0<1),valMinus _ _ _ _ (by decide : 0<1),
        valPlus _ _ _ _ (by decide : 0<1),valDbl _ _ _ _ (by decide : 0<1)]
      ring
    | cons b w =>
      have lt:=posLt w
      have l : pos w<2*2^w.length := by omega
      have r : 2^w.length+pos w<2*2^w.length := by omega
      cases b <;>
        simp only [Pi.add_apply,Pi.sub_apply,unit,X,Y,twice,lft,rgt,get,read,proj,
          Bool.false_eq_true,if_false,if_true,List.length_cons,pos,solve,
          valMinus _ _ _ _ l,valMinus _ _ _ _ r,valDbl _ _ _ _ l,valDbl _ _ _ _ r,
          valPlus _ _ _ _ l,valPlus _ _ _ _ r,cutLeft _ _ _ _ lt,cutRight,
          valMinus _ _ _ _ lt,valPlus _ _ _ _ lt] <;> ring
end DiatomicSlots
namespace DiatomicSlots
open DiatomicState Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
variable {n : ℕ}

def see (i : Fin n) : ℕ → Obs → V 8 n → R
  | 0, _, _ => 0
  | d+1, p, x => p [] * x i +
    see i d (fun t=>p (false::t)) (step false x) +
    see i d (fun t=>p (true::t)) (step true x)

lemma addP (i : Fin n) (d : ℕ) (p q : Obs) (x : V 8 n) :
    see i d (p+q) x=see i d p x+see i d q x := by
  induction d generalizing p q x with
  | zero => simp [see]
  | succ d ih =>
    simp only [see]
    simp only [Pi.add_apply,add_mul]
    rw [←Pi.add_def (fun t=>p (false::t)) (fun t=>q (false::t)),
      ←Pi.add_def (fun t=>p (true::t)) (fun t=>q (true::t)),ih,ih]
    abel
lemma zeroP (i : Fin n) (d : ℕ) (x : V 8 n) : see i d 0 x=0 := by
  have e := addP i d 0 0 x
  rw [zero_add] at e
  exact (add_left_cancel (show see i d 0 x+0=see i d 0 x+see i d 0 x by simpa only [add_zero] using e)).symm
lemma subP (i : Fin n) (d : ℕ) (p q : Obs) (x : V 8 n) :
    see i d (p-q) x=see i d p x-see i d q x := by
  rw [eq_sub_iff_add_eq,←addP,sub_add_cancel]
lemma addV (i : Fin n) (d : ℕ) (p : Obs) (x y : V 8 n) :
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
lemma subV (i : Fin n) (d : ℕ) (p : Obs) (x y : V 8 n) :
    see i d p (x-y)=see i d p x-see i d p y := by
  rw [eq_sub_iff_add_eq,←addV,sub_add_cancel]
lemma dblV (i : Fin n) (d : ℕ) (p : Obs) (x : V 8 n) :
    see i d p ((2:DiatomicState.Z 8) • x)=see i d p x+see i d p x := by
  rw [two_smul,addV]
lemma seeUnit (i : Fin n) (d c : ℕ) (x : V 8 n) :
    see i (d+1) (unit c) x=value c 0*x i := by
  rw [see]
  change value c 0*x i + see i d 0 _ + see i d 0 _ = _
  rw [zeroP,zeroP,add_zero,add_zero]

lemma last (i : Fin n) (d : ℕ) (p : Obs) (x : V 8 n)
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

def Deep (i : Fin n) : Prop := ∀ (w : List Bool) (x : V 8 n), w.length=9 → run w x i=0
variable {i : Fin n}
lemma seeX (hi : Deep i) (p : Obs) (x : V 8 n) :
    see i 9 (X p) x=see i 9 p (step false x) := by
  rw [show 9=8+1 by decide,see]
  change (0:R)*x i + see i 8 p _ + see i 8 0 _ = _
  rw [zero_mul,zero_add,zeroP,add_zero]
  exact (last _ _ _ _ (fun w hw=>hi (false::w) x (by simp [hw]))).symm
lemma seeY (hi : Deep i) (p : Obs) (x : V 8 n) :
    see i 9 (Y p) x=see i 9 p (step true x) := by
  rw [show 9=8+1 by decide,see]
  change (0:R)*x i + see i 8 0 _ + see i 8 p _ = _
  rw [zero_mul,zero_add,zeroP,zero_add]
  exact (last _ _ _ _ (fun w hw=>hi (true::w) x (by simp [hw]))).symm

end
end DiatomicSlots
namespace DiatomicSlots
open DiatomicState Matrix DiatomicBatch
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 6000
variable {n : ℕ} {i : Fin n}

def pairValue (i : Fin n) (p : Duo) (x : V 8 (2*n)) :=
  see i 9 (lft p) (DiatomicState.solve (l x)) + see i 9 (rgt p) (DiatomicState.solve (r x))

lemma reduceRow (hi : Deep i) (hn : Reg 8 n) (c s : ℕ) (p q : Duo) (x : V 8 (2*n)) :
    pairValue i (DiatomicSlots.solve c s p q) (K 8 (2*n) *ᵥ x) =
      value c 0 * l x i + value s 0 * r x i +
      pairValue i p (A 8 (2*n) 0 *ᵥ x) + pairValue i q (A 8 (2*n) 1 *ᵥ x) := by
  obtain ⟨f,g⟩:=rule c s p q
  have e:=congrArg (fun a=>see i 9 a (l x)) f
  have u:=congrArg (fun a=>see i 9 a (r x)) g
  obtain ⟨hl,hr⟩:=calcK hn x
  obtain ⟨ha,hb,hc,hd⟩:=calcA hn x
  simp only [pairValue,hl,hr,ha,hb,hc,hd,addV,subV,two_smul]
  simp only [twice,addP,subP,seeX hi,seeY hi,show ∀ t : ℕ, ∀ y : V 8 n,
    see i 9 (unit t) y=value t 0*y i from fun t y=> seeUnit i 8 t y] at e u
  linear_combination e+u

lemma blankVal (i : Fin n) (x : V 8 (2*n)) : pairValue i blank x=0 := by
  have h : lft blank=0 ∧ rgt blank=0 := by
    constructor <;> funext w <;> simp [lft,rgt,blank,get,read,proj,value,slot]
  rw [pairValue,h.1,h.2,zeroP,zeroP,zero_add]

lemma subValue (hi : Deep i) (hn : Reg 8 n) (hn' : Reg 8 (2*n))
    (k : ℕ) (p : Row) (x : V 8 (2*n)) :
    pairValue i (DiatomicSlots.sub k p) (K 8 (2*n) *ᵥ x)=see (ev i) k (get p) x := by
  induction k generalizing p x with
  | zero => rw [DiatomicSlots.sub,blankVal,see]
  | succ k ih =>
    rw [DiatomicSlots.sub,reduceRow hi hn,see]
    have t (b : Bool) (y : Row) :
        pairValue i (DiatomicSlots.sub k y) (A 8 (2*n) b.toNat *ᵥ x) =
        see (ev i) k (get y) (step b x) := by
      have r:=ih y (step b x)
      rw [step,hn'.mul] at r
      exact r
    have tf:=t false
    have tt:=t true
    simp only [Bool.toNat_false,Bool.toNat_true] at tf tt
    rw [tf,tt]
    have z : value 0 0=0:=by decide
    simp only [z,zero_mul,add_zero]
    have g (b : Bool) : get (child b p) = fun t=>get p (b::t) := funext (childGet p b)
    rw [g,g]
    rfl

lemma moveFun (hi : Deep i) (hn : Reg 8 n) (hn' : Reg 8 (2*n))
    (k : ℕ) (p : Row) :
    see (ev i) k (get p) (DiatomicState.solve (unitV 8 (ev i))) =
    see i 9 (get (act k p)) (DiatomicState.solve (unitV 8 i)) := by
  have a : l (unitV 8 (ev i))=unitV 8 i := by
    funext u
    simp [l,unitV,ev]
  have b : r (unitV 8 (ev i))=0 := by
    funext u
    simp [r,unitV,ev,od]
  rw [←subValue hi hn hn',hn'.mul,pairValue,a,b,show DiatomicState.solve (0 : V 8 n)=0 from
    mulVec_zero _,zeroV,add_zero]
  rfl
end
end DiatomicSlots
namespace DiatomicSlots
open DiatomicState Matrix DiatomicBatch
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
variable {n : ℕ} {i : Fin n}

def iz (i : Fin n) (t : Bool) := if t then od i else ev i

lemma seedVal (hi : Deep i) (hn : Reg 8 n) (hn' : Reg 8 (2*n))
    (u v : Bool) :
    (K 8 (2*n))⁻¹ (iz i u) (iz i v)=
    see i 9 (get (seed u v)) (DiatomicState.solve (unitV 8 i)) := by
  let e:=unitV 8 (iz i v)
  let x:=DiatomicState.solve e
  have eq : (K 8 (2*n))⁻¹ (iz i u) (iz i v)=x (iz i u) := by
    have f : e=Pi.single (iz i v) 1 := by funext t;simp [e,unitV,Pi.single_apply]
    simp [x,f,DiatomicState.solve]
  rw [eq]
  have a:=reduceRow hi hn (if u then 0 else 1) (if u then 1 else 0) blank blank x
  have t : K 8 (2*n) *ᵥ x=e:=hn'.mul _
  have z : DiatomicState.solve (0 : V 8 n)=0 := mulVec_zero _
  have f : l e=(if v then 0 else unitV 8 i) ∧ r e=(if v then unitV 8 i else 0) := by
    cases v <;> constructor <;> funext t <;> simp [l,r,e,iz,unitV,od,ev]
  rw [t,blankVal,blankVal,pairValue,f.1,f.2] at a
  cases u <;> cases v <;>
    simp only [Bool.false_eq_true,if_true,if_false,z,zeroV,zero_add,add_zero,
      show value 0 0=0 by decide,show value 1 0=1 by decide,zero_mul,one_mul] at a <;> exact a.symm

def obs (m a : ℕ) (p : Row) :=
  see (zeroI m a) 9 (get p) (DiatomicState.solve (unitV 8 (zeroI m a)))
variable {m a : ℕ}
lemma high (m : ℕ) (h : 4≤a) : Deep (zeroI m a) := by
  intro w x hw
  have hi : 8+1 ≤ 2^a := by
    have:=Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have e:=obsDiv w.reverse hi (zeroI m a) rfl x
  rw [List.reverse_reverse,List.length_reverse,hw,show (2:R)^9=0 by decide,zero_dvd_iff] at e
  exact e
lemma regNext (m a : ℕ) : Reg 8 (2*order m a) := by
  rw [←nextOrd]
  exact regOrd ..
lemma rise (h : 4≤a) (p : Row) : obs m a (act 9 p) = obs m (a+1) p := by
  rw [obs,←moveFun (high m h) (regOrd ..) (regNext ..)]
  let atN := fun (n : ℕ) (hn : 0<n) => see (⟨0,hn⟩ : Fin n) 9 (get p)
    (DiatomicState.solve (unitV 8 (⟨0,hn⟩ : Fin n)))
  change _=atN (order m (a+1)) (by unfold order;positivity)
  simp only [nextOrd]
  rfl
lemma start (h : 4≤a) (u v : Bool) :
    obs m a (seed u v) = DiatomicBatch.corner 8 m a ⟨u.toNat,by cases u <;> decide⟩
      ⟨v.toNat,by cases v <;> decide⟩ := by
  rw [obs,←seedVal (high m h) (regOrd ..) (regNext ..)]
  let atN:=fun (n : ℕ) (hn : 2≤n) => (K 8 n)⁻¹ (⟨u.toNat,by cases u <;> simp <;> omega⟩ : Fin n)
    (⟨v.toNat,by cases v <;> simp <;> omega⟩ : Fin n)
  change _=atN (order m (a+1)) (by have : 0<2^(a+1)*(m+1):=by positivity
                                   unfold order;omega)
  simp only [nextOrd]
  cases u <;> cases v <;> rfl
lemma obsDelta (h : 4≤a) (p : Row) :
    obs m a (delta 9 p)=obs m (a+2) p-obs m a p := by
  have eq : get (delta 9 p)=get (act 9 (act 9 p))-get p := by
    funext w
    exact valMinus _ _ _ _ (posLt w)
  rw [obs,eq,subP]
  exact congrArg (fun y=>y-obs m a p) ((rise h (act 9 p)).trans (rise (by omega) p))
lemma riseN (h : 4≤a) (p : Row) (t : ℕ) :
    obs m a ((act 9)^[t] p)=obs m (a+t) p := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply,ih,rise (by omega)]
    rfl
lemma deltaN (h : 4≤a) (p : Row) (t : ℕ) :
    obs m a ((delta 9)^[t] p)=(fwdDiff (2:ℕ))^[t] (fun r=>obs m r p) a := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',obsDelta h,ih (by omega),ih h]
    rfl
end
end DiatomicSlots
namespace DiatomicSlots
open DiatomicState Matrix DiatomicBatch
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 3000
variable {n : ℕ} {i : Fin n} {a m : ℕ}
lemma seeDiv (i : Fin n) (d k : ℕ) (p : Obs) (x : V 8 n)
    (h : ∀ w : List Bool, w.length<d → (2:R)^k ∣ p w*run w x i) :
    (2:R)^k ∣ see i d p x := by
  induction d generalizing p x with
  | zero => exact dvd_zero _
  | succ d ih =>
    rw [see]
    refine dvd_add (dvd_add (h [] (by simp)) (ih _ _ ?_)) (ih _ _ ?_)
    · intro w hw
      exact h (false::w) (by simp [hw])
    · intro w hw
      exact h (true::w) (by simp [hw])

lemma erase {x : R} {k : ℕ} (h : k≤9) (e : (2:R)^(9-k)*x=0) : (2:R)^k ∣ x := by
  have z : (((2^(9-k)*x.val:ℕ):R))=0 := by push_cast;simpa using e
  have y := (ZMod.natCast_eq_zero_iff _ 512).mp z
  have v : 2^(9-k)*2^k ∣ 2^(9-k)*x.val := by rw [←pow_add,Nat.sub_add_cancel h];exact y
  have t : 2^k ∣ x.val := Nat.dvd_of_mul_dvd_mul_left (by positivity) v
  have t':=Nat.cast_dvd_cast (α:=R) t
  push_cast at t'
  simpa using t'

lemma result {k : ℕ} (h : k≤9) {p : Row} (hp : check k p=true)
    (w : List Bool) (hw : w.length<k) :
    (2:R)^k ∣ (2:R)^w.length*get p w := by
  have u := List.all_eq_true.mp hp w.length (List.mem_range.mpr hw)
  simp only [beq_iff_eq] at u
  have t:=posLt w
  let d:=w.length
  let m:=2^d
  let c:=2^(9-k+d)
  have hc : c≤511 := by
    have r : 9-k+d≤8 := by unfold d;omega
    exact le_trans (Nat.pow_le_pow_right (by decide) r) (by decide)
  have v : trim m (c*trim m (p d)) % radix^m=0 := u
  have f : value (linear m c 0 (p d)) (pos w)=0 := by
    have z (t : ℕ) : trim t 0=0 := Nat.zero_and _
    rw [linear,z,zero_add,value,←lower m _ _ t,v]
    simp [slot]
  rw [linVal _ _ _ _ _ t hc,show value 0 (pos w)=0 by simp [value,slot],zero_add] at f
  apply erase h
  rw [←mul_assoc,←pow_add]
  unfold c at f
  push_cast at f
  exact f
lemma pass {k : ℕ} (hk : k≤9) (ha : 4≤a) {p : Row} (hp : check k p=true) :
    (2:R)^k ∣ obs m a p := by
  apply seeDiv
  intro w _
  have hi : 8+1≤2^a := le_trans (by decide : 9≤2^4) (Nat.pow_le_pow_right (by decide) ha)
  have t:=obsDiv w.reverse hi (zeroI m a) rfl (DiatomicState.solve (unitV 8 (zeroI m a)))
  rw [List.reverse_reverse,List.length_reverse] at t
  by_cases hw : w.length<k
  · obtain ⟨z,hz⟩:=t
    rw [hz,←mul_assoc,mul_comm (get p w)]
    exact dvd_mul_of_dvd_left (result hk hp w hw) _
  exact dvd_mul_of_dvd_right ((pow_dvd_pow _ (le_of_not_gt hw)).trans t) _
end
end DiatomicSlots
namespace DiatomicSlots
open DiatomicState DiatomicBatch Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
lemma localEq (x y : ℕ → R) (k a : ℕ) (h : ∀ b, a≤b → x b=y b) :
    (fwdDiff (2:ℕ))^[k] x a=(fwdDiff (2:ℕ))^[k] y a := by
  induction k generalizing a with
  | zero => exact h a le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', fwdDiff, fwdDiff,
      ih (a+2) (fun b hb=>h b (by omega)),ih a h]
lemma applied (m a t k : ℕ) (u v : Bool) (ha : 4≤a) (hk : k≤9)
    (h : check k (transfer 9 t u v)=true) :
    (2:R)^k ∣ (fwdDiff (2:ℕ))^[4] (fun b=>DiatomicBatch.corner 8 m b
      ⟨u.toNat,by cases u <;> decide⟩ ⟨v.toNat,by cases v <;> decide⟩) (a+t) := by
  have g:=pass (m:=m) hk ha h
  rw [transfer,riseN ha,deltaN (by omega)] at g
  exact (localEq _ (fun b=>DiatomicBatch.corner 8 m b ⟨u.toNat,by cases u <;> decide⟩
    ⟨v.toNat,by cases v <;> decide⟩) 4 (a+t)
    (fun b hb=>start (m:=m) (a:=b) (by omega) u v)) ▸ g
end
end DiatomicSlots
namespace DiatomicSlots
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
lemma leftOK : check 8 (transfer 9 4 false false) = true := by decide +kernel
lemma bothOK : check 7 (transfer 9 4 false true) = true := by decide +kernel
lemma rightOK : check 9 (transfer 9 4 true true) = true := by decide +kernel
end DiatomicSlots

theorem stern_diatomic_inverse_corner_fourth_difference (m a : ℕ) (ha : 8≤a) :
    let C := fun i j : Fin 2 => fun u : ℕ => DiatomicBatch.corner 8 m u i j
    (2:ZMod 512)^8 ∣ (fwdDiff (2:ℕ))^[4] (C 0 0) a ∧
    (2:ZMod 512)^7 ∣ (fwdDiff (2:ℕ))^[4] (C 0 1) a ∧
    (2:ZMod 512)^9 ∣ (fwdDiff (2:ℕ))^[4] (C 1 1) a := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le' (show 4≤a by omega)
  have k:=DiatomicSlots.applied m b 4
  have h : 4≤b:=by omega
  exact ⟨k 8 false false h (by decide) DiatomicSlots.leftOK,
         k 7 false true h (by decide) DiatomicSlots.bothOK,
         k 9 true true h (by decide) DiatomicSlots.rightOK⟩
