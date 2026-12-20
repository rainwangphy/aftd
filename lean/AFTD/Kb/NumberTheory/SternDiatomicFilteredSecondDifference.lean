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
import AFTD.Kb.NumberTheory.SternDiatomicUnshiftedFilterModEight
import AFTD.Kb.NumberTheory.SternDiatomicFourColumnResponses
import AFTD.Kb.NumberTheory.AdjugateTwoCornerPrincipalMinor
import AFTD.Kb.NumberTheory.SternDiatomicEvenNeighbors
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.V

/-!
# stern_diatomic_filtered_second_difference

Topic: elementary_number_theory   Node: be67aeb9bb69

Provenance: original. Related work: OP-3911, arXiv:2612.26228 §5.1, Conjecture 5.2. Higher differences under doubling for the shift-four determinant of the three-term half-filter. See experiment 69731.

For every nonnegative j, let b(i) be the floor of half the sum of the three consecutive diatomic values starting at i, and let F(n) be the integer determinant of the order-n matrix with entry b(i+l+4) at zero-based row i and column l. Then F(128j+126) minus twice F(64j+62) plus F(32j+30) is divisible by 256.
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

abbrev C := ℤ × ℤ × ℤ × ℤ
abbrev M := C × C × C × C
abbrev G := M × M × M

def dot (a b : C) : ℤ:=a.1*b.1+a.2.1*b.2.1+a.2.2.1*b.2.2.1+a.2.2.2*b.2.2.2
def readM (a b : M) := dot a.1 b.1+dot a.2.1 b.2.1+dot a.2.2.1 b.2.2.1+dot a.2.2.2 b.2.2.2
def readG (a b : G) := readM a.1 b.1+readM a.2.1 b.2.1+readM a.2.2 b.2.2
def mulC (a : ℤ) (b : C) : C := (a*b.1,a*b.2.1,a*b.2.2.1,a*b.2.2.2)
def prodC (a b : C) : M := (mulC a.1 b,mulC a.2.1 b,mulC a.2.2.1 b,mulC a.2.2.2 b)

lemma rd (a b c : C) : dot (a+b) c=dot a c+dot b c := by
  simp only [dot,Prod.fst_add,Prod.snd_add];ring
lemma rm (a b c : M) : readM (a+b) c=readM a c+readM b c := by
  simp only [readM,Prod.fst_add,Prod.snd_add,rd];ring
lemma rg (a b c : G) : readG (a+b) c=readG a c+readG b c := by
  simp only [readG,Prod.fst_add,Prod.snd_add,rm];ring

namespace Base
variable (b : Base n)
def col (c : C) := c.1 • b.r+c.2.1 • b.u+c.2.2.1 • b.v+c.2.2.2 • b.t
def rect (g : ℕ → ℤ) (x : Z n) : C := (form g x b.r,form g x b.u,form g x b.v,form g x b.t)
def mat (g : ℕ → ℤ) : M := (b.rect g b.r,b.rect g b.u,b.rect g b.v,b.rect g b.t)
def gram : G := (b.mat (DiatomicRep.B 0),b.mat (DiatomicRep.A 0),b.mat (DiatomicRep.A 1))
lemma rc (g : ℕ → ℤ) (x : Z n) (a : ℤ) (c : C) :
    dot (mulC a c) (b.rect g x)=a*form g x (b.col c) := by
  simp only [dot,mulC,rect,col,right,rs];ring
lemma outer (g : ℕ → ℤ) (x y : C) :
    readM (prodC x y) (b.mat g)=form g (b.col x) (b.col y) := by
  simp only [readM,prodC,mat,rc]
  simp only [col,left,ls]
lemma plus (x y : C) : b.col (x+y)=b.col x+b.col y := by
  simp only [col,Prod.fst_add,Prod.snd_add,add_smul]
  abel
lemma minus (x y : C) : b.col (x-y)=b.col x-b.col y := by
  simp only [col,Prod.fst_sub,Prod.snd_sub,sub_smul]
  abel
end Base

@[reducible] def size (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => 2*size n i
@[reducible] def Tree : ℕ → Type
  | 0 => C
  | i+1 => Tree i × Tree i
abbrev Tri (i : ℕ) := Tree i × Tree i × Tree i
def add : (i : ℕ) → Tree i → Tree i → Tree i
  | 0,x,y => (fun a b : C => a+b) x y
  | i+1,(x,y),(a,b) => (add i x a,add i y b)
def sub : (i : ℕ) → Tree i → Tree i → Tree i
  | 0,x,y => (fun a b : C => a-b) x y
  | i+1,(x,y),(a,b) => (sub i x a,sub i y b)
def empty : (i : ℕ) → Tree i
  | 0 => (0:C)
  | i+1 => (empty i,empty i)
def pack (b : Base n) : (i : ℕ) → Tree i → Z (size n i)
  | 0,x => b.col x
  | i+1,(x,y) => zip (pack b i x) (pack b i y)

lemma zipAdd {m : ℕ} (x y p q : Z m) : zip (x+p) (y+q)=zip x y+zip p q := by
  funext j
  simp only [zip,Pi.add_apply]
  cases (DiatomicBlocks.perm m).symm j <;> rfl
lemma zipSub {m : ℕ} (x y p q : Z m) : zip (x-p) (y-q)=zip x y-zip p q := by
  funext j
  simp only [zip,Pi.sub_apply]
  cases (DiatomicBlocks.perm m).symm j <;> rfl

variable (b : Base n)
lemma packAdd (i : ℕ) (x y : Tree i) : pack b i (add i x y)=pack b i x+pack b i y := by
  induction i with
  | zero => exact b.plus x y
  | succ i ih =>
    obtain ⟨x₁,x₂⟩:=x
    obtain ⟨p,q⟩:=y
    rw [add,pack,pack,pack,ih,ih,zipAdd] <;> rfl
lemma packSub (i : ℕ) (x y : Tree i) : pack b i (sub i x y)=pack b i x-pack b i y := by
  induction i with
  | zero => exact b.minus x y
  | succ i ih =>
    obtain ⟨x₁,x₂⟩:=x
    obtain ⟨p,q⟩:=y
    rw [sub,pack,pack,pack,ih,ih,zipSub] <;> rfl
lemma packZero (i : ℕ) : pack b i (empty i)=0 := by
  induction i with
  | zero => simp [pack,empty,Base.col] <;> rfl
  | succ i ih =>
    rw [empty,pack,ih]
    funext j
    simp only [zip]
    cases (DiatomicBlocks.perm (size n i)).symm j <;> rfl

def low (i : ℕ) (m : Tri (i+1)) : Tri i :=
  let (x,y) : Tree i × Tree i:=m.1
  let (u,v) : Tree i × Tree i:=m.2.1
  let (p,q) : Tree i × Tree i:=m.2.2
  (y,add i (add i x u) (add i v p),add i (add i x y) (add i v (add i p q)))
def high (i : ℕ) (m : Tri (i+1)) : Tri i :=
  let (x,y) : Tree i × Tree i:=m.1
  let (u,v) : Tree i × Tree i:=m.2.1
  let (p,q) : Tree i × Tree i:=m.2.2
  (add i x (add i (add i y y) (add i q q)),sub i (sub i u y) q,add i (add i x u) (add i v p))
def lin (i : ℕ) (m : Tri i) (z : Z (size n i)) :=
  K₀ (pack b i m.1) z+X₀ (pack b i m.2.1) z+Y₀ (pack b i m.2.2) z
lemma splitLin (i : ℕ) (m : Tri (i+1)) (x y : Z (size n i)) :
    lin b (i+1) m (zip x y)=lin b i (low i m) x+lin b i (high i m) y := by
  obtain ⟨⟨a,f⟩,⟨c,e⟩,⟨g,h⟩⟩:=m
  simp only [lin,low,high,packAdd,packSub,pack,kz,xz,yz,left,ln]
  ring

def block : (i : ℕ) → Tri i → Tree i → G
  | 0,m,y => (prodC m.1 y,prodC m.2.1 y,prodC m.2.2 y)
  | i+1,m,(x,y) => block i (low i m) x + block i (high i m) y

lemma blockEval (i : ℕ) (m : Tri i) (y : Tree i) :
    readG (block i m y) b.gram=lin b i m (pack b i y) := by
  induction i with
  | zero => simp only [readG,block,Base.gram,Base.outer,lin,pack]
  | succ i ih =>
    obtain ⟨x,y⟩:=y
    rw [block,rg,ih,ih,pack,splitLin]

def table (i : ℕ) (x y : Tree i) := block i (x,empty i,empty i) y
lemma tableEval (i : ℕ) (x y : Tree i) :
    K₀ (pack b i x) (pack b i y) = readG (table i x y) b.gram := by
  simp only [table,blockEval,lin,packZero,zl,add_zero]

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

def checks (k a d : C) (t : ℤ) :=
    (8:ℤ) ∣ k.1+4*d.2.1-t ∧
    (4:ℤ) ∣ k.2.1+a.1 ∧ (4:ℤ) ∣ k.2.2.1+d.1 ∧
    (2:ℤ) ∣ k.2.2.2+a.2.2.1 ∧
    (2:ℤ) ∣ a.2.1-a.2.2.1-d.2.1 ∧
    (2:ℤ) ∣ d.2.2.1-a.2.2.1-d.2.1

lemma headLaw {b : Base n} (h : Law b) (k a d : C) (t : ℤ) (e : checks k a d t) (z : Z n) :
    (8:ℤ) ∣ K₀ (b.col k) z + X₀ (b.col a) z + Y₀ (b.col d) z-t*K₀ b.r z := by
  obtain ⟨e1,e2,e3,e4,e5,e6⟩:=e
  have f1:=dvd_mul_of_dvd_left e1 (K₀ b.r z)
  have f2:=mul_dvd_mul e2 (h.ku z)
  have f3:=mul_dvd_mul e3 (h.kv z)
  have f4:=mul_dvd_mul e4 (h.kt z)
  have f5:=mul_dvd_mul e5 (h.au z)
  have f6:=mul_dvd_mul e6 (h.dv z)
  have f7:=dvd_mul_of_dvd_right (h.t8 z) a.2.2.1
  have f8:=dvd_mul_of_dvd_right (h.r8 z) d.2.1
  have f9:=dvd_mul_of_dvd_right (h.at8 z) a.2.2.2
  have f10:=dvd_mul_of_dvd_right (h.dt8 z) d.2.2.2
  have f11:=dvd_mul_of_dvd_right (h.ar z) a.1
  have f12:=dvd_mul_of_dvd_right (h.dr z) d.1
  simp only [Base.col,left,ls,add_mul,mul_add,sub_mul,mul_sub,←mul_assoc] at f1 f2 f3 f4 f5 f6 f7 f8 f11 f12 ⊢
  ring_nf at f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 ⊢
  omega

instance decChecks (k a d : C) (t : ℤ) : Decidable (checks k a d t) := by unfold checks;infer_instance
def test : (i : ℕ) → Tri i → ℤ → ℤ → Bool
  | 0,m,x,y => decide (y=0) && @decide (checks m.1 m.2.1 m.2.2 x) (decChecks _ _ _ _)
  | i+1,m,x,y => test i (low i m) x 0 && test i (high i m) y 0

lemma sz (n i : ℕ) (h : 0 < n) : 0 < size n i := by
  induction i with
  | zero => exact h
  | succ i ih => rw [size];omega

lemma ok {b : Base n} (h : Law b) (i : ℕ) (m : Tri i) (x y : ℤ)
    (e : test i m x y=true) (z : Z (size n i)) :
    (8:ℤ) ∣ lin b i m z-x*(b.L*atN z 0)-y*(b.L*atN z 1) := by
  induction i generalizing x y with
  | zero =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [e.1,zero_mul,sub_zero,←b.kr]
    exact headLaw h _ _ _ _ e.2 z
  | succ i ih =>
    rw [test,Bool.and_eq_true] at e
    obtain ⟨p,q,rfl⟩:=unzip z
    have u:=ih _ _ _ e.1 p
    have v:=ih _ _ _ e.2 q
    rw [splitLin,z0 (sz n i b.hn),z1 (sz n i b.hn)]
    simp only [zero_mul,sub_zero] at u v
    omega

def solve (i : ℕ) (x : Tree i) (a b : ℤ) := test i (x,empty i,empty i) a b
lemma valid {b : Base n} (h : Law b) (i : ℕ) (x : Tree i) (a c : ℤ)
    (e : solve i x a c=true) (z : Z (size n i)) :
    (8:ℤ) ∣ K₀ (pack b i x) z-a*(b.L*atN z 0)-c*(b.L*atN z 1) := by
  have f:=ok h i (x,empty i,empty i) a c e z
  simpa only [lin,packZero,zl,add_zero] using f

def first : (i : ℕ) → Tree i → C
  | 0,x => x
  | i+1,(x,_) => first i x
lemma fstVal (b : Base n) (i : ℕ) (x : Tree i) :
    b.L*atN (pack b i x) 0=dot (first i x) (b.rect (DiatomicRep.B 0) b.r) := by
  induction i with
  | zero =>
    rw [←b.kr,pack,first]
    simp only [dot,Base.rect,Base.col,right,rs]
  | succ i ih =>
    obtain ⟨x,y⟩:=x
    rw [pack,z0 (sz _ _ b.hn),first,ih]
lemma sndVal (b : Base n) (i : ℕ) (x y : Tree i) :
    b.L*atN (pack b (i+1) (x,y)) 1=dot (first i y) (b.rect (DiatomicRep.B 0) b.r) := by
  rw [pack,z1 (sz _ _ b.hn),fstVal]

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
set_option synthInstance.maxSize 4096
set_option linter.unusedSimpArgs false
variable {n : ℕ}

namespace Scheme
set_option maxRecDepth 16000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 8000000

def x2 : Tree 2 := (((-4,-2,1,0),(-2,1,-1,0)),((-4,-2,0,0),(1,-2,-2,-1)))
lemma validx2 : solve 2 x2 1 0=true := by decide +kernel

def y2 : Tree 2 := (((0,-2,0,-1),(-3,0,-2,-1)),((-2,1,-1,0),(0,-1,-2,0)))
lemma validy2 : solve 2 y2 0 1=true := by decide +kernel

def rawa2 : G := (((-12,26,37,16),(26,22,26,10),(37,26,30,11),(16,10,11,4)),((138,46,-26,-6),(46,15,-16,-4),(-26,-16,-17,-6),(-6,-4,-6,-2)),((155,74,30,13),(74,33,7,4),(30,7,-14,-4),(13,4,-4,-1)))
lemma certifya2 : table 2 x2 x2=rawa2 := by decide +kernel

def rawb2 : G := (((12,14,40,3),(30,11,39,10),(40,10,47,12),(16,4,18,5)),((38,17,9,22),(5,6,-6,6),(-26,-4,-28,-7),(-8,-1,-9,-2)),((92,22,81,32),(37,12,30,15),(1,4,-8,4),(2,2,-1,2)))
lemma certifyb2 : table 2 x2 y2=rawb2 := by decide +kernel

def rawc2 : G := (((30,13,51,8),(13,4,16,4),(51,16,68,15),(8,4,15,2)),((-5,4,-20,4),(4,1,0,2),(-20,0,-31,-2),(4,2,-2,3)),((41,12,28,17),(12,3,11,4),(28,11,14,14),(17,4,14,6)))
lemma certifyc2 : table 2 y2 y2=rawc2 := by decide +kernel

def x3 : Tree 3 := ((((2,-1,-2,0),(-4,-2,-1,0)),((-2,-1,1,-1),(2,-1,-2,0))),(((0,-2,0,-1),(-4,0,0,-1)),((2,1,0,-1),(-3,0,-1,-1))))
lemma validx3 : solve 3 x3 1 0=true := by decide +kernel

def y3 : Tree 3 := ((((-4,-2,0,0),(0,-2,0,-1)),((2,-1,0,0),(1,0,-1,0))),(((-2,-1,1,-1),(2,-1,-2,0)),((0,-2,-1,-1),(-4,1,1,0))))
lemma validy3 : solve 3 y3 0 1=true := by decide +kernel

def rawa3 : G := (((306,119,170,116),(119,26,58,47),(170,58,80,72),(116,47,72,48)),((-191,-46,-74,-59),(-46,51,3,17),(-74,3,-22,-14),(-59,17,-14,-1)),((-18,90,20,52),(90,86,53,71),(20,53,21,37),(52,71,37,51)))
lemma certifya3 : table 3 x3 x3=rawa3 := by decide +kernel

def rawb3 : G := (((68,106,84,52),(58,17,20,14),(36,67,47,33),(39,34,29,19)),((18,-41,-56,-26),(35,85,-6,24),(13,12,-19,-1),(30,43,-15,8)),((76,157,1,47),(40,135,35,51),(33,89,12,30),(39,112,19,38)))
lemma certifyb3 : table 3 x3 y3=rawb3 := by decide +kernel

def rawc3 : G := (((-6,71,25,27),(71,-16,13,2),(25,13,22,10),(27,2,10,4)),((33,64,7,22),(64,144,-4,43),(7,-4,-16,-6),(22,43,-6,11)),((19,59,22,22),(59,200,56,75),(22,56,4,17),(22,75,17,27)))
lemma certifyc3 : table 3 y3 y3=rawc3 := by decide +kernel

def x4 : Tree 4 := (((((-4,0,-1,-1),(-2,1,-1,0)),((-2,1,-2,0),(-4,-2,1,0))),(((-2,1,-1,0),(2,-1,-2,0)),((-4,-2,1,0),(-2,-1,1,-1)))),((((-4,-2,0,0),(0,-2,0,-1)),((-4,0,0,-1),(-4,-2,0,0))),(((-4,0,-1,-1),(-2,-1,1,-1)),((-4,-2,0,0),(1,0,0,0)))))
lemma validx4 : solve 4 x4 1 0=true := by decide +kernel

def y4 : Tree 4 := (((((0,-2,0,-1),(-4,0,0,-1)),((-4,-2,0,0),(0,-2,0,-1))),(((0,-2,-1,-1),(-2,1,1,0)),((0,-2,0,-1),(-3,-2,0,0)))),((((-2,1,-1,0),(2,-1,-2,0)),((-4,-2,1,0),(-2,-1,1,-1))),(((2,1,-2,-1),(0,0,1,0)),((-2,1,-1,0),(0,1,0,-1)))))
lemma validy4 : solve 4 y4 0 1=true := by decide +kernel

def rawa4 : G := (((2600,1472,-225,495),(1472,830,-73,280),(-225,-73,-20,-30),(495,280,-30,96)),((2300,-182,777,232),(-182,-370,158,-68),(777,158,126,106),(232,-68,106,17)),((5505,1477,756,794),(1477,222,300,186),(756,300,56,128),(794,186,128,110)))
lemma certifya4 : table 4 x4 x4=rawa4 := by decide +kernel

def rawb4 : G := (((1764,894,-204,751),(982,481,-85,395),(-124,-74,-9,-24),(332,161,-28,137)),((474,507,641,245),(-313,-69,125,-93),(314,191,112,121),(11,52,85,16)),((2652,1522,553,1008),(597,404,219,244),(397,197,49,151),(368,225,90,145)))
lemma certifyb4 : table 4 x4 y4=rawb4 := by decide +kernel

def rawc4 : G := (((1094,557,-121,492),(557,268,-58,251),(-121,-58,-2,-37),(492,251,-37,202)),((-53,72,270,-23),(72,80,177,23),(270,177,85,116),(-23,23,116,3)),((1189,694,326,441),(694,375,174,255),(326,174,21,125),(441,255,125,173)))
lemma certifyc4 : table 4 y4 y4=rawc4 := by decide +kernel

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
def jentry (L : ℤ) (x y : Z n) (i j : ℕ) := L*atN x j + L*atN y i-K₀ x y
def face (b : Base n) (i : ℕ) (x y : Tree i) (p q : ℕ) :=
  jentry b.L (pack b i x) (pack b i y) p q
def next (i : ℕ) (x : Tree (i+1)) := first i ((x : Tree i × Tree i).2)
lemma nxtVal (b : Base n) (i : ℕ) (x : Tree (i+1)) :
    b.L*atN (pack b (i+1) x) 1=dot (next i x) (b.rect (DiatomicRep.B 0) b.r) := by
  obtain ⟨x,y⟩:=x
  exact sndVal b i x y
set_option maxHeartbeats 5000000
variable (b : Base n)

def a2 := face b 2 x2 x2 0 0
lemma evala2 : a2 b =
      (4)*K₀ b.r b.r+(-56)*K₀ b.r b.u+(-72)*K₀ b.r b.v+(-32)*K₀ b.r b.t+
      (-22)*K₀ b.u b.u+(-52)*K₀ b.u b.v+(-20)*K₀ b.u b.t+(-30)*K₀ b.v b.v+
      (-22)*K₀ b.v b.t+(-4)*K₀ b.t b.t+(-138)*X₀ b.r b.r+(-92)*X₀ b.r b.u+
      (52)*X₀ b.r b.v+(12)*X₀ b.r b.t+(-15)*X₀ b.u b.u+(32)*X₀ b.u b.v+
      (8)*X₀ b.u b.t+(17)*X₀ b.v b.v+(12)*X₀ b.v b.t+(2)*X₀ b.t b.t+
      (-155)*Y₀ b.r b.r+(-148)*Y₀ b.r b.u+(-60)*Y₀ b.r b.v+(-26)*Y₀ b.r b.t+
      (-33)*Y₀ b.u b.u+(-14)*Y₀ b.u b.v+(-8)*Y₀ b.u b.t+(14)*Y₀ b.v b.v+
      (8)*Y₀ b.v b.t+(1)*Y₀ b.t b.t := by
  simp only [a2,face,jentry,tableEval,certifya2,fstVal]
  simp only [x2,rawa2,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def b2 := face b 2 x2 y2 0 1
lemma evalb2 : b2 b =
      (-16)*K₀ b.r b.r+(-48)*K₀ b.r b.u+(-80)*K₀ b.r b.v+(-20)*K₀ b.r b.t+
      (-11)*K₀ b.u b.u+(-49)*K₀ b.u b.v+(-14)*K₀ b.u b.t+(-47)*K₀ b.v b.v+
      (-30)*K₀ b.v b.t+(-5)*K₀ b.t b.t+(-38)*X₀ b.r b.r+(-22)*X₀ b.r b.u+
      (17)*X₀ b.r b.v+(-14)*X₀ b.r b.t+(-6)*X₀ b.u b.u+(10)*X₀ b.u b.v+
      (-5)*X₀ b.u b.t+(28)*X₀ b.v b.v+(16)*X₀ b.v b.t+(2)*X₀ b.t b.t+
      (-92)*Y₀ b.r b.r+(-59)*Y₀ b.r b.u+(-82)*Y₀ b.r b.v+(-34)*Y₀ b.r b.t+
      (-12)*Y₀ b.u b.u+(-34)*Y₀ b.u b.v+(-17)*Y₀ b.u b.t+(8)*Y₀ b.v b.v+
      (-3)*Y₀ b.v b.t+(-2)*Y₀ b.t b.t := by
  simp only [b2,face,jentry,tableEval,certifyb2,nxtVal b 1,fstVal]
  simp only [x2,y2,rawb2,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def c2 := face b 2 y2 y2 1 1
lemma evalc2 : c2 b =
      (-34)*K₀ b.r b.r+(-24)*K₀ b.r b.u+(-104)*K₀ b.r b.v+(-16)*K₀ b.r b.t+
      (-4)*K₀ b.u b.u+(-32)*K₀ b.u b.v+(-8)*K₀ b.u b.t+(-68)*K₀ b.v b.v+
      (-30)*K₀ b.v b.t+(-2)*K₀ b.t b.t+(5)*X₀ b.r b.r+(-8)*X₀ b.r b.u+
      (40)*X₀ b.r b.v+(-8)*X₀ b.r b.t+(-1)*X₀ b.u b.u+(-4)*X₀ b.u b.t+
      (31)*X₀ b.v b.v+(4)*X₀ b.v b.t+(-3)*X₀ b.t b.t+(-41)*Y₀ b.r b.r+
      (-24)*Y₀ b.r b.u+(-56)*Y₀ b.r b.v+(-34)*Y₀ b.r b.t+(-3)*Y₀ b.u b.u+
      (-22)*Y₀ b.u b.v+(-8)*Y₀ b.u b.t+(-14)*Y₀ b.v b.v+(-28)*Y₀ b.v b.t+
      (-6)*Y₀ b.t b.t := by
  simp only [c2,face,jentry,tableEval,certifyc2,nxtVal b 1]
  simp only [y2,rawc2,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def a3 := face b 3 x3 x3 0 0
lemma evala3 : a3 b =
      (-302)*K₀ b.r b.r+(-240)*K₀ b.r b.u+(-344)*K₀ b.r b.v+(-232)*K₀ b.r b.t+
      (-26)*K₀ b.u b.u+(-116)*K₀ b.u b.v+(-94)*K₀ b.u b.t+(-80)*K₀ b.v b.v+
      (-144)*K₀ b.v b.t+(-48)*K₀ b.t b.t+(191)*X₀ b.r b.r+(92)*X₀ b.r b.u+
      (148)*X₀ b.r b.v+(118)*X₀ b.r b.t+(-51)*X₀ b.u b.u+(-6)*X₀ b.u b.v+
      (-34)*X₀ b.u b.t+(22)*X₀ b.v b.v+(28)*X₀ b.v b.t+(1)*X₀ b.t b.t+
      (18)*Y₀ b.r b.r+(-180)*Y₀ b.r b.u+(-40)*Y₀ b.r b.v+(-104)*Y₀ b.r b.t+
      (-86)*Y₀ b.u b.u+(-106)*Y₀ b.u b.v+(-142)*Y₀ b.u b.t+(-21)*Y₀ b.v b.v+
      (-74)*Y₀ b.v b.t+(-51)*Y₀ b.t b.t := by
  simp only [a3,face,jentry,tableEval,certifya3,fstVal]
  simp only [x3,rawa3,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def b3 := face b 3 x3 y3 0 1
lemma evalb3 : b3 b =
      (-72)*K₀ b.r b.r+(-168)*K₀ b.r b.u+(-120)*K₀ b.r b.v+(-92)*K₀ b.r b.t+
      (-17)*K₀ b.u b.u+(-87)*K₀ b.u b.v+(-48)*K₀ b.u b.t+(-47)*K₀ b.v b.v+
      (-62)*K₀ b.v b.t+(-19)*K₀ b.t b.t+(-18)*X₀ b.r b.r+(6)*X₀ b.r b.u+
      (43)*X₀ b.r b.v+(-4)*X₀ b.r b.t+(-85)*X₀ b.u b.u+(-6)*X₀ b.u b.v+
      (-67)*X₀ b.u b.t+(19)*X₀ b.v b.v+(16)*X₀ b.v b.t+(-8)*X₀ b.t b.t+
      (-76)*Y₀ b.r b.r+(-197)*Y₀ b.r b.u+(-34)*Y₀ b.r b.v+(-86)*Y₀ b.r b.t+
      (-135)*Y₀ b.u b.u+(-124)*Y₀ b.u b.v+(-163)*Y₀ b.u b.t+(-12)*Y₀ b.v b.v+
      (-49)*Y₀ b.v b.t+(-38)*Y₀ b.t b.t := by
  simp only [b3,face,jentry,tableEval,certifyb3,nxtVal b 2,fstVal]
  simp only [x3,y3,rawb3,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def c3 := face b 3 y3 y3 1 1
lemma evalc3 : c3 b =
      (2)*K₀ b.r b.r+(-144)*K₀ b.r b.u+(-48)*K₀ b.r b.v+(-56)*K₀ b.r b.t+
      (16)*K₀ b.u b.u+(-26)*K₀ b.u b.v+(-4)*K₀ b.u b.t+(-22)*K₀ b.v b.v+
      (-20)*K₀ b.v b.t+(-4)*K₀ b.t b.t+(-33)*X₀ b.r b.r+(-128)*X₀ b.r b.u+
      (-14)*X₀ b.r b.v+(-44)*X₀ b.r b.t+(-144)*X₀ b.u b.u+(8)*X₀ b.u b.v+
      (-86)*X₀ b.u b.t+(16)*X₀ b.v b.v+(12)*X₀ b.v b.t+(-11)*X₀ b.t b.t+
      (-19)*Y₀ b.r b.r+(-118)*Y₀ b.r b.u+(-44)*Y₀ b.r b.v+(-44)*Y₀ b.r b.t+
      (-200)*Y₀ b.u b.u+(-112)*Y₀ b.u b.v+(-150)*Y₀ b.u b.t+(-4)*Y₀ b.v b.v+
      (-34)*Y₀ b.v b.t+(-27)*Y₀ b.t b.t := by
  simp only [c3,face,jentry,tableEval,certifyc3,nxtVal b 2]
  simp only [y3,rawc3,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def a4 := face b 4 x4 x4 0 0
lemma evala4 : a4 b =
      (-2608)*K₀ b.r b.r+(-2944)*K₀ b.r b.u+(448)*K₀ b.r b.v+(-992)*K₀ b.r b.t+
      (-830)*K₀ b.u b.u+(146)*K₀ b.u b.v+(-560)*K₀ b.u b.t+(20)*K₀ b.v b.v+
      (60)*K₀ b.v b.t+(-96)*K₀ b.t b.t+(-2300)*X₀ b.r b.r+(364)*X₀ b.r b.u+
      (-1554)*X₀ b.r b.v+(-464)*X₀ b.r b.t+(370)*X₀ b.u b.u+(-316)*X₀ b.u b.v+
      (136)*X₀ b.u b.t+(-126)*X₀ b.v b.v+(-212)*X₀ b.v b.t+(-17)*X₀ b.t b.t+
      (-5505)*Y₀ b.r b.r+(-2954)*Y₀ b.r b.u+(-1512)*Y₀ b.r b.v+(-1588)*Y₀ b.r b.t+
      (-222)*Y₀ b.u b.u+(-600)*Y₀ b.u b.v+(-372)*Y₀ b.u b.t+(-56)*Y₀ b.v b.v+
      (-256)*Y₀ b.v b.t+(-110)*Y₀ b.t b.t := by
  simp only [a4,face,jentry,tableEval,certifya4,fstVal]
  simp only [x4,rawa4,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def b4 := face b 4 x4 y4 0 1
lemma evalb4 : b4 b =
      (-1768)*K₀ b.r b.r+(-1880)*K₀ b.r b.u+(328)*K₀ b.r b.v+(-1084)*K₀ b.r b.t+
      (-481)*K₀ b.u b.u+(159)*K₀ b.u b.v+(-556)*K₀ b.u b.t+(9)*K₀ b.v b.v+
      (52)*K₀ b.v b.t+(-137)*K₀ b.t b.t+(-474)*X₀ b.r b.r+(-194)*X₀ b.r b.u+
      (-955)*X₀ b.r b.v+(-256)*X₀ b.r b.t+(69)*X₀ b.u b.u+(-316)*X₀ b.u b.v+
      (41)*X₀ b.u b.t+(-112)*X₀ b.v b.v+(-206)*X₀ b.v b.t+(-16)*X₀ b.t b.t+
      (-2652)*Y₀ b.r b.r+(-2119)*Y₀ b.r b.u+(-950)*Y₀ b.r b.v+(-1376)*Y₀ b.r b.t+
      (-404)*Y₀ b.u b.u+(-416)*Y₀ b.u b.v+(-469)*Y₀ b.u b.t+(-49)*Y₀ b.v b.v+
      (-241)*Y₀ b.v b.t+(-145)*Y₀ b.t b.t := by
  simp only [b4,face,jentry,tableEval,certifyb4,nxtVal b 3,fstVal]
  simp only [x4,y4,rawb4,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

def c4 := face b 4 y4 y4 1 1
lemma evalc4 : c4 b =
      (-1098)*K₀ b.r b.r+(-1112)*K₀ b.r b.u+(240)*K₀ b.r b.v+(-984)*K₀ b.r b.t+
      (-268)*K₀ b.u b.u+(116)*K₀ b.u b.v+(-502)*K₀ b.u b.t+(2)*K₀ b.v b.v+
      (74)*K₀ b.v b.t+(-202)*K₀ b.t b.t+(53)*X₀ b.r b.r+(-144)*X₀ b.r b.u+
      (-540)*X₀ b.r b.v+(46)*X₀ b.r b.t+(-80)*X₀ b.u b.u+(-354)*X₀ b.u b.v+
      (-46)*X₀ b.u b.t+(-85)*X₀ b.v b.v+(-232)*X₀ b.v b.t+(-3)*X₀ b.t b.t+
      (-1189)*Y₀ b.r b.r+(-1388)*Y₀ b.r b.u+(-652)*Y₀ b.r b.v+(-882)*Y₀ b.r b.t+
      (-375)*Y₀ b.u b.u+(-348)*Y₀ b.u b.v+(-510)*Y₀ b.u b.t+(-21)*Y₀ b.v b.v+
      (-250)*Y₀ b.v b.t+(-173)*Y₀ b.t b.t := by
  simp only [c4,face,jentry,tableEval,certifyc4,nxtVal b 3]
  simp only [y4,rawc4,readG,readM,dot,Base.gram,Base.mat,Base.rect,
    next,first,DiatomicRep.symm _ b.u b.r,
    DiatomicRep.symm _ b.v b.r,
    DiatomicRep.symm _ b.t b.r,
    DiatomicRep.symm _ b.v b.u,
    DiatomicRep.symm _ b.t b.u,
    DiatomicRep.symm _ b.t b.v]
  omega

lemma residues (h : Law b) (g : Bits b) :
    (8:ℤ) ∣ a2 b-4 ∧ (8:ℤ) ∣ a3 b-4 ∧ (8:ℤ) ∣ a4 b-4 ∧
    (16:ℤ) ∣ b2 b-8 ∧ (16:ℤ) ∣ b3 b-8 ∧ (16:ℤ) ∣ b4 b-8 ∧
    (8:ℤ) ∣ c2 b ∧ (16:ℤ) ∣ c3 b-c2 b ∧ (16:ℤ) ∣ c4 b-c2 b ∧
    (32:ℤ) ∣ a4 b-2*a3 b+a2 b-16 ∧ (64:ℤ) ∣ c4 b-2*c3 b-3*c2 b := by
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
  rw [evala2,evalb2,evalc2,evala3,evalb3,evalc3,evala4,evalb4,evalc4]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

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
variable {L : ℤ}
def good (x : Z n) (L : ℤ) (i : ℕ) := ∀ z, (8:ℤ) ∣ K₀ x z-L*atN z i
lemma exact8 (i : Fin n) (x : Z n) (h : good x L i.val) :
    ∃ t, sol L i=(full n).det • x + (8:ℤ) • t := by
  have a (j : Fin n) : (8:ℤ) ∣ ((Pi.single i L) - full n *ᵥ x : Z n) j := by
    have g:=h (Pi.single j 1)
    rw [DiatomicRep.symm,kk,single_dotProduct,one_mul,atN,dif_pos i.isLt] at g
    simp only [Pi.sub_apply,Pi.single_apply,eq_comm] at g ⊢
    split_ifs at * <;> first | omega | simp_all
  choose y hy using a
  have t : (Pi.single i L)-full n *ᵥ x=(8:ℤ) • y := funext hy
  have f:=congrArg (fun v=> (full n).adjugate *ᵥ v) t
  rw [mulVec_sub,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at f
  exact ⟨_,by rw [add_comm];exact sub_eq_iff_eq_add.mp f⟩

lemma near64 (i j : Fin n) (x y : Z n) (hx : good x L i.val) (hy : good y L j.val)
    (ho : ¬2 ∣ (full n).det) :
    (64:ℤ) ∣ (full n).det*joint L x y i j-L^2*(full n).adjugate i j := by
  obtain ⟨z,hz⟩:=exact8 i x hx
  obtain ⟨t,ht⟩:=exact8 j y hy
  apply cancel ho 6
  have zz : sol L i=(full n).det • x+(4:ℤ) • ((2:ℤ) • z) := by
    rw [smul_smul];exact hz
  have tt : sol L j=(full n).det • y+(4:ℤ) • ((2:ℤ) • t) := by
    rw [smul_smul];exact ht
  rw [identity i j x y _ _ zz tt,ls,rs]
  exact ⟨-K₀ z t,by norm_num;ring⟩

lemma minorErr8 {a b c x y z : ℤ} (ha : (4:ℤ) ∣ a) (hb : (8:ℤ) ∣ b) (hc : (8:ℤ) ∣ c)
    (ex : (64:ℤ) ∣ x-a) (ey : (64:ℤ) ∣ y-b) (ez : (64:ℤ) ∣ z-c) :
    (256:ℤ) ∣ (x*z-y^2)-(a*c-b^2) := by
  have gx : (4:ℤ) ∣ x := by omega
  have gy : (4:ℤ) ∣ y+b := by omega
  have gc : (4:ℤ) ∣ c:=by omega
  rw [show x*z-y^2-(a*c-b^2)=x*(z-c)+(x-a)*c-(y-b)*(y+b) by ring]
  exact dvd_sub (dvd_add (mul_dvd_mul gx ez) (mul_dvd_mul ex gc)) (mul_dvd_mul ey gy)

lemma rawGap (m : ℕ) (h : n=m+2) (x y : Z n) (hx : good x L 0) (hy : good y L 1)
    (hn : n%4=0)
    (ha : (4:ℤ) ∣ jentry L x x 0 0) (hb : (8:ℤ) ∣ jentry L x y 0 1) (hz : (8:ℤ) ∣ jentry L y y 1 1) :
    (256:ℤ) ∣ L^4*gap m-(full n).det*(jentry L x x 0 0*jentry L y y 1 1-jentry L x y 0 1^2) := by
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
  have Z:=near64 j j y y hy hy ho
  have eA : joint L x x i i=jentry L x x 0 0 := by simp [joint,jentry,atN,i];ring
  have eB : joint L x y i j=jentry L x y 0 1 := by simp [joint,jentry,atN,i,j];ring
  have eZ : joint L y y j j=jentry L y y 1 1 := by simp [joint,jentry,atN,j];ring
  rw [eA] at A
  rw [eB] at B
  rw [eZ] at Z
  have H:=minorErr8 (dvd_mul_of_dvd_right ha D) (dvd_mul_of_dvd_right hb D)
    (dvd_mul_of_dvd_right hz D) (dvd_sub_comm.mp A) (dvd_sub_comm.mp B) (dvd_sub_comm.mp Z)
  apply cancel ho 8
  change (256:ℤ) ∣ D*(L^4*gap m-D*(jentry L x x 0 0*jentry L y y 1 1-jentry L x y 0 1^2))
  rw [show D*(L^4*gap m-D*(jentry L x x 0 0*jentry L y y 1 1-jentry L x y 0 1^2))=
      (L^2*C i i*(L^2*C j j)-(L^2*C i j)^2)-(D*jentry L x x 0 0*(D*jentry L y y 1 1)-(D*jentry L x y 0 1)^2)
      by linear_combination -L^4*E]
  exact H


lemma con (i m : ℕ) (b : Base n) (h : Law b)
    (eq : size n i=m+2) (h4 : size n i%4=0) (d : (8:ℤ) ∣ (full (size n i)).det-5)
    (x y : Tree i) (sx : solve i x 1 0=true) (sy : solve i y 0 1=true)
    (ha : (8:ℤ) ∣ face b i x x 0 0-4) (hb : (16:ℤ) ∣ face b i x y 0 1-8)
    (hc : (8:ℤ) ∣ face b i y y 1 1) :
    (256:ℤ) ∣ b.L^4*gap m-5*(face b i x x 0 0*face b i y y 1 1-face b i x y 0 1^2) := by
  have hx : good (pack b i x) b.L 0:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid h _ _ _ _ sx z
  have hy : good (pack b i y) b.L 1:=fun z=>by
    simpa only [one_mul,zero_mul,sub_zero] using valid h _ _ _ _ sy z
  have a : (4:ℤ) ∣ face b i x x 0 0:=by omega
  have c : (8:ℤ) ∣ face b i x y 0 1:=by omega
  have e:=rawGap m eq _ _ hx hy h4 a c hc
  have g : (32:ℤ) ∣ face b i x x 0 0*face b i y y 1 1-face b i x y 0 1^2 := by
    apply dvd_sub (mul_dvd_mul a hc)
    rw [sq]
    exact mul_dvd_mul (show (4:ℤ) ∣ face b i x y 0 1 by omega) c
  have z:=mul_dvd_mul d g
  simp only [face] at z ⊢
  rw [sub_mul] at z
  omega

lemma products {x y z p q r a b c : ℤ}
    (hx : (8:ℤ) ∣ x-4) (hy : (8:ℤ) ∣ y-4) (hz : (8:ℤ) ∣ z-4)
    (hp : (16:ℤ) ∣ p-8) (hq : (16:ℤ) ∣ q-8) (hr : (16:ℤ) ∣ r-8)
    (ha : (8:ℤ) ∣ a) (hb : (16:ℤ) ∣ b-a) (hc : (16:ℤ) ∣ c-a)
    (h : (32:ℤ) ∣ z-2*y+x-16) (g : (64:ℤ) ∣ c-2*b-3*a) :
    (256:ℤ) ∣ (z*c-r^2)-2*(y*b-q^2)+(x*a-p^2) := by
  obtain ⟨X,hX⟩:=hx
  obtain ⟨Y,hY⟩:=hy
  obtain ⟨P,hP⟩:=hp
  obtain ⟨Q,hQ⟩:=hq
  obtain ⟨R,hR⟩:=hr
  obtain ⟨A,hA⟩:=ha
  obtain ⟨B,hB⟩:=hb
  obtain ⟨U,hU⟩:=h
  obtain ⟨V,hV⟩:=g
  rw [show z=32*U+2*y-x+16 by omega,show c=64*V+2*b+3*a by omega,
    show b=16*B+a by omega,hA,show x=8*X+4 by omega,show y=8*Y+4 by omega,
    show p=16*P+8 by omega,show q=16*Q+8 by omega,show r=16*R+8 by omega]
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

lemma conclude (j : ℕ) :
    (256:ℤ) ∣ gap (128*j+126)-2*gap (64*j+62)+gap (32*j+30) := by
  obtain ⟨b,odd,h,g⟩:=stern_diatomic_four_column_responses j
  obtain ⟨a,a',a'',q,q',q'',c,c',c'',r,s⟩:=residues b h g
  have k:=products a a' a'' q q' q'' c c' c'' r s
  have d2 : (8:ℤ) ∣ (full (size (8*j+8) 2)).det-5 := by
    rw [show size (8*j+8) 2=16*(2*j+1)+16 by simp only [size];omega]
    exact DiatomicEight.end8 _
  have d3 : (8:ℤ) ∣ (full (size (8*j+8) 3)).det-5 := by
    rw [show size (8*j+8) 3=16*(4*j+3)+16 by simp only [size];omega]
    exact DiatomicEight.end8 _
  have d4 : (8:ℤ) ∣ (full (size (8*j+8) 4)).det-5 := by
    rw [show size (8*j+8) 4=16*(8*j+7)+16 by simp only [size];omega]
    exact DiatomicEight.end8 _
  have c3p : (8:ℤ) ∣ c3 b:=by omega
  have c4p : (8:ℤ) ∣ c4 b:=by omega
  have e2:=con 2 (32*j+30) b h (by simp only [size];omega) (by simp only [size];omega)
    d2 x2 y2 validx2 validy2 a q c
  have e3:=con 3 (64*j+62) b h (by simp only [size];omega) (by simp only [size];omega)
    d3 x3 y3 validx3 validy3 a' q' c3p
  have e4:=con 4 (128*j+126) b h (by simp only [size];omega) (by simp only [size];omega)
    d4 x4 y4 validx4 validy4 a'' q'' c4p
  apply cancel (x:=b.L^4) (by simpa only [Int.prime_two.dvd_pow_iff_dvd (by decide : 4≠0)] using odd) 8
  simp only [a2,a3,a4,b2,b3,b4,c2,c3,c4] at k
  rw [mul_add,mul_sub,show b.L^4*(2*gap (64*j+62))=2*(b.L^4*gap (64*j+62)) by ring]
  norm_num only [show (2:ℤ)^8=256 by norm_num]
  omega

end Scheme
end
end DiatomicCube

theorem stern_diatomic_filtered_second_difference (j : ℕ) :
    let b := fun i : ℕ => (((sternDiatomic i+sternDiatomic (i+1)+sternDiatomic (i+2))/2 : ℕ) : ℤ)
    let F := fun n : ℕ => (Matrix.of (fun i l : Fin n => b (i.val+l.val+4))).det
    (256:ℤ) ∣ F (128*j+126)-2*F (64*j+62)+F (32*j+30) := by
  exact DiatomicCube.Scheme.conclude j
