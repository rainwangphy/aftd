import AFTD.Prelude
import AFTD.Kb.Tcs.TrivalentCoreFourCutResidualDependence
import AFTD.Kb.Tcs.C

/-!
# forked_core_pair_mass_obstruction

Topic: graphs   Node: c6ac54fade4d

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4. Auxiliary statement for the nearest-layer rank approach.

An explicit 48-vertex core with 20 tips has a nonzero distance-profile-invariant signed tip weighting whose whole one-time response and all ordered two-cut component-mass bins vanish. An eight-tip retained-side pair and the original six-to-nine vertex pair/triple cell both detect it. The tree, polynomial recurrence and cut tables are explicit.
-/

set_option maxRecDepth 60000
set_option maxHeartbeats 5000000
open Finset
namespace ForkedCore
inductive Tree
  | tip (id : ℕ) | one (s : Tree) | two (s t : Tree) | three (s t u : Tree)
def skeleton : Tree := (.three (.two (.two (.two (.two (.tip 8) (.tip 9)) (.tip 7)) (.tip 6)) (.tip 0)) (.two (.two (.tip 2) (.tip 3)) (.tip 1)) (.two (.tip 4) (.tip 5)))
def graft : Tree → Tree
  | .tip i => .two (.tip (2*i)) (.one (.tip (2*i+1)))
  | .one s => .one (graft s)
  | .two s t => .two (graft s) (graft t)
  | .three s t u => .three (graft s) (graft t) (graft u)
def old : ℕ → ℤ | 0 | 7 => 1 | 1 | 6 => -1 | _ => 0
def signs (w : ℕ → ℤ) (i : ℕ) := if i%2=0 then w (i/2) else -(w (i/2))
def mass (w : ℕ → ℤ) : Tree → ℤ
  | .tip i => w i | .one s => mass w s | .two s t => mass w s+mass w t
  | .three s t u => mass w s+mass w t+mass w u

variable {R : Type*} [CommRing R]
def step (z x : R) := 1+z*(x-1)
def code (z U : R) : Tree → R
  | .tip _ => U | .one s => step z (code z U s)
  | .two s t => step z (code z U s*code z U t)
  | .three s t u => step z (code z U s*code z U t*code z U u)
def response (w : ℕ → ℤ) (z U : R) : Tree → R → R
  | .tip i,B => (w i : R)*B
  | .one s,B => response w z U s (step z B)
  | .two s t,B => response w z U s (step z (B*code z U t))+
       response w z U t (step z (B*code z U s))
  | .three s t u,B => response w z U s (step z (B*code z U t*code z U u))+
       response w z U t (step z (B*code z U s*code z U u))+
       response w z U u (step z (B*code z U s*code z U t))
theorem graft_code (z U : R) (T : Tree) :
    code z U (graft T)=code z (step z (U*step z U)) T := by
  induction T <;> simp_all [code,graft]
theorem graft_response (w : ℕ → ℤ) (z U : R) (T : Tree) (B : R) :
    response (signs w) z U (graft T) B =
    z*(1-z)*(response w z (step z (U*step z U)) T B-(mass w T : R)) := by
  induction T generalizing B with
  | tip i =>
    have e : signs w (2*i)=w i := by simp [signs]
    have f : signs w (2*i+1)= -w i := by simp [signs,Nat.add_div]
    simp only [graft,response,code,step,e,f,mass,Int.cast_neg]; ring
  | one _ ih => simp only [graft,response,graft_code,mass,ih]
  | two _ _ ih jh => simp only [graft,response,graft_code,mass,ih,jh,Int.cast_add]; ring
  | three _ _ _ ih jh kh => simp only [graft,response,graft_code,mass,ih,jh,kh,Int.cast_add]; ring
theorem zero_core (z U : R) : response old z U skeleton 1=0 := by
  simp only [skeleton,response,code,old,Int.cast_one,Int.cast_neg,Int.cast_zero,
    zero_mul,zero_add,add_zero,one_mul,neg_mul,step]
  ring
theorem zero_forked (z U : R) : response (signs old) z U (graft skeleton) 1=0 := by
  rw [graft_response,zero_core]
  have z0 : mass old skeleton=0 := by decide
  simp [z0]

def bits : Tree → ℕ
  | .tip i => 2^i | .one s => bits s | .two s t => bits s ||| bits t
  | .three s t u => bits s ||| bits t ||| bits u
def splits : Tree → List ℕ
  | .tip i => [2^i] | .one s => splits s ++ [bits s]
  | .two s t => splits s ++ splits t ++ [bits (.two s t)]
  | .three s t u => splits s ++ splits t ++ splits u ++ [bits (.three s t u)]
def tree := graft skeleton
def cuts := (splits tree).dropLast
def wm (i : ℕ) : ℤ := signs old i
def info (b : ℕ) : ℕ × ℤ := (List.range 20).foldl (fun x i =>
    if b.testBit i then (x.1+1,x.2+wm i) else x) (0,0)
def both := cuts ++ cuts.map (fun b => 1048575-b)
def singleTable : Array ℤ := both.foldl (fun tbl C =>
    let (h,w):=info C
    tbl.modify h (·+w)) (Array.replicate 21 0)
def interiorRow (C : ℕ) : Array ℤ := cuts.foldl (fun tab D =>
    let A:=C &&& D
    if A=0 || A=C then tab else
      let (i,w):=info A
      let (j,v):=info (C-A)
      (tab.modify i (·+w)).modify j (·+v)) (Array.replicate 21 0)
def interiorData : List (ℕ × Array ℤ) := both.map (fun C => ((info C).1,interiorRow C))
def cutPairCell (h r : Fin 21) : ℤ := ((interiorData.filter (fun c => c.1=h.val)).map (fun c => c.2[r.val]!)).sum
def span (S : ℕ) : ℕ := 1+(cuts.filter (fun e => (S &&& e) != 0 && (S &&& e) != S)).length
def lateCell : ℤ := (List.range 20).foldl (fun a i => (List.range 20).foldl (fun b j =>
    let S:=2^i ||| 2^j
    if i=j || span S != 6 then b else
      b+wm i*(((List.range 20).filter (fun k => k != i && k != j && span (S ||| 2^k)==9)).length : ℤ)) a) 0
def smallCell : ℤ := (List.range 20).foldl (fun a i => (List.range 20).foldl (fun b j =>
    let S:=2^i ||| 2^j
    if i=j || span S != 6 then b else
      b+wm i*((both.filter (fun C => (info C).1==8 && C &&& S==S)).length : ℤ)) a) 0
def profile (i : ℕ) := ((List.range 20).map (fun j => 21 ^ span (2^i ||| 2^j))).sum
def invariantTipSigns : Bool := (List.range 20).all (fun i => (List.range 20).all (fun j =>
    wm i==wm j || profile i  !=  profile j))
def integerRows : List (ℕ × Array ℤ) := [
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (4,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (6,#[0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (8,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (10,#[0,-1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (4,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (6,#[0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (1,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (2,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (4,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (16,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,-2,0,0,0,-1,0,-1,0,-1,0,0,0,-1,0,-3,0,-9,-28,0,0]),
  (19,#[0,3,0,0,0,1,0,1,0,1,0,0,0,1,0,3,0,9,26,0,0]),
  (19,#[0,3,0,0,0,1,0,1,0,1,0,0,0,1,0,3,0,9,26,0,0]),
  (18,#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]),
  (14,#[0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0]),
  (19,#[0,2,0,0,0,0,0,1,0,1,0,0,0,2,0,3,0,9,28,0,0]),
  (19,#[0,-3,0,0,0,0,0,-1,0,-1,0,0,0,-2,0,-3,0,-9,-26,0,0]),
  (19,#[0,-3,0,0,0,0,0,-1,0,-1,0,0,0,-2,0,-3,0,-9,-26,0,0]),
  (18,#[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]),
  (12,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,-2,0,0,0,0,0,0,0,-1,0,-1,0,-2,0,-3,0,-9,-28,0,0]),
  (19,#[0,3,0,0,0,0,0,0,0,1,0,1,0,2,0,3,0,9,26,0,0]),
  (19,#[0,3,0,0,0,0,0,0,0,1,0,1,0,2,0,3,0,9,26,0,0]),
  (18,#[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0]),
  (10,#[0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (16,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,2,0,0,0,1,0,0,0,1,0,1,0,1,0,3,0,9,28,0,0]),
  (19,#[0,-3,0,0,0,-1,0,0,0,-1,0,-1,0,-1,0,-3,0,-9,-26,0,0]),
  (19,#[0,-3,0,0,0,-1,0,0,0,-1,0,-1,0,-1,0,-3,0,-9,-26,0,0]),
  (18,#[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]),
  (14,#[0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (19,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (18,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (16,#[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])]
set_option maxRecDepth 60000 in
set_option maxHeartbeats 5000000 in
theorem interiorData_eq : interiorData=integerRows := by decide

end ForkedCore

open ForkedCore in
theorem forked_core_pair_mass_obstruction :
    (∀ a z : ℚ,response (signs old) z (1+z*a) tree 1=0) ∧
    cuts.length=47 ∧ bits tree=1048575 ∧ invariantTipSigns=true ∧
    singleTable=Array.replicate 21 0 ∧ (∀ h r : Fin 21,cutPairCell h r=0) ∧
    smallCell=2 ∧ lateCell=2 := by
  refine ⟨fun a z => zero_forked z _,by decide,by decide,by decide,by decide,?_,by decide,by decide⟩
  simp only [cutPairCell,interiorData_eq]
  decide
