import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests

/-!
# fifteen_site_balanced_crossing_histogram_obstruction

Topic: graphs   Node: 94da198bc1e8

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On an explicit fifteen-site tree with eight terminal labels and a balanced split, a nonzero signed weighting gives zero in every terminal-count and span-size bin, both over all subsets and restricted to subsets crossing the balanced split. The two-time ordered pair-to-triple cell with hull sizes four and six has signed value minus two. The signed early pair count over oriented edge sides containing fewer than four terminals is two.
-/

namespace SharedTerminalFactor
-- The first coordinate records each nonempty subset with activity to one less
-- than its size. The second also multiplies it by the sum of its leaf weights.
abbrev Pair (R : Type*) := R × R
abbrev TreeCode (R : Type*) := Pair R × Pair R
variable {R : Type*} [CommRing R]
def plus (x y : Pair R) : Pair R := (x.1+y.1,x.2+y.2)
def minus (x y : Pair R) : Pair R := (x.1-y.1,x.2-y.2)
def scale (z : R) (x : Pair R) : Pair R := (z*x.1,z*x.2)
def forest (a : R) (x y : Pair R) : Pair R :=
  (x.1+y.1+a*x.1*y.1,x.2*(1+a*y.1)+y.2*(1+a*x.1))
def leaf (z b : R) : TreeCode R := ((z,b*z),(z,b*z))
def unary (z : R) (x : TreeCode R) : TreeCode R := (scale z x.1,x.2)
def join (a z : R) (x y : TreeCode R) : TreeCode R :=
  (scale z (forest a x.1 y.1),plus (plus x.2 y.2) (scale z (minus (forest a x.1 y.1) (plus x.1 y.1))))
def triple (a z : R) (x y w : TreeCode R) : TreeCode R :=
  let k:=forest a (forest a x.1 y.1) w.1
  (scale z k,plus (plus (plus x.2 y.2) w.2) (scale z (minus k (plus (plus x.1 y.1) w.1))))
def left (a z : R) : TreeCode R :=
  join a z (leaf z (-1)) (triple a z (leaf z 0) (leaf z 0) (unary z (leaf z 1)))
def right (a z : R) : TreeCode R :=
  join a z (leaf z 1) (join a z (leaf z (-1)) (join a z (leaf z 1) (unary z (leaf z (-1)))))
theorem residues (a z : R) :
    (a*z^2+z+1)*(left a z).1.2=(z-1)*(left a z).1.1 ∧
    (a*z^2+z+1)*(right a z).1.2=-(z-1)*(right a z).1.1 := by
  simp only [left,right,triple,join,leaf,unary,plus,minus,scale,forest]
  constructor <;> ring
theorem obstruction :
    (∀ a z : ℚ,(left a z).1.2*(right a z).1.1+(right a z).1.2*(left a z).1.1=0 ∧
      (left a z).2.2+(right a z).2.2=0) ∧ (left (0:ℚ) 2).1.2≠0 := by
  constructor
  · intro a z
    simp only [left,right,triple,join,leaf,unary,plus,minus,scale,forest]
    constructor <;> ring
  · norm_num [left,triple,join,leaf,unary,plus,minus,scale,forest]
end SharedTerminalFactor
namespace SharedSplitTable
-- Rows list the terminal set beyond each of the fourteen edges in the rooted core.
def sides : List ℕ := [1,1,2,4,7,8,15,16,16,32,48,64,112,128]
inductive Core
  | tip (labelBit : ℕ) | one (u : Core) | two (u v : Core) | three (u v w : Core)
def mask : Core → ℕ
  | .tip k => k
  | .one u => mask u
  | .two u v => mask u ||| mask v
  | .three u v w => mask u ||| mask v ||| mask w
def descendantMasks : Core → List ℕ
  | .tip k => [k]
  | .one u => descendantMasks u ++ [mask u]
  | .two u v => descendantMasks u ++ descendantMasks v ++ [mask u ||| mask v]
  | .three u v w => descendantMasks u ++ descendantMasks v ++ descendantMasks w ++ [mask u ||| mask v ||| mask w]
def core : Core := .three
  (.two (.three (.one (.tip 1)) (.tip 2) (.tip 4)) (.tip 8))
  (.two (.two (.one (.tip 16)) (.tip 32)) (.tip 64)) (.tip 128)
def marks : List (ℕ × ℤ) := [(1,1),(2,0),(4,0),(8,-1),(16,-1),(32,1),(64,-1),(128,1)]
def crosses (s k : ℕ) : Bool := (s &&& k)!=0 && (s &&& k)!=s
def terminals (s : ℕ) := marks.filter (fun x => s &&& x.1 != 0)
def hull (s : ℕ) := 1+(sides.filter (crosses s)).length
def bins (balancedOnly : Bool) : Array ℤ :=
  (List.range 256).foldl (fun h s =>
    let T:=terminals s
    if s=0 || (balancedOnly && !crosses s 15) then h else
      let k:=T.length*16+(if T.length=1 then 2 else hull s)
      h.modify k (·+(T.map Prod.snd).sum)) (Array.replicate 144 0)
def laterCell : ℤ :=
  (marks.map (fun i => (marks.map (fun j => (marks.map (fun k =>
    if i.1≠j.1 ∧ i.1≠k.1 ∧ j.1≠k.1 ∧ hull (i.1 ||| j.1)=4 ∧ hull (i.1 ||| j.1 ||| k.1)=6 then i.2 else 0)).sum)).sum)).sum

def strictMinorityCell : ℤ :=
  let smallSides := (sides ++ sides.map (fun s => 255-s)).filter (fun s => (terminals s).length < 4)
  (marks.map (fun i => (marks.map (fun j =>
    let pair := i.1 ||| j.1
    if i.1 ≠ j.1 ∧ hull pair = 4 then
      i.2 * ((smallSides.filter (fun s => s &&& pair == pair)).length : ℤ)
    else 0)).sum)).sum

end SharedSplitTable

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem fifteen_site_balanced_crossing_histogram_obstruction :
    (SharedSplitTable.descendantMasks SharedSplitTable.core).dropLast=SharedSplitTable.sides ∧ (SharedSplitTable.descendantMasks SharedSplitTable.core).length=15 ∧
    SharedSplitTable.bins false=Array.replicate 144 0 ∧ SharedSplitTable.bins true=Array.replicate 144 0 ∧ SharedSplitTable.laterCell= -2 ∧ SharedSplitTable.strictMinorityCell=2 := by
  decide
