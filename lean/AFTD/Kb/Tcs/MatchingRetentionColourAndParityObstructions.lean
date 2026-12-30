import AFTD.Prelude
import AFTD.Kb.Tcs.MatchingRetentionOmissionObstruction
import AFTD.Kb.Tcs.MatchingRetentionTransferObstruction
import AFTD.Kb.Tcs.MatchingRetentionSeparateGaps

/-!
# matching_retention_colour_and_parity_obstructions

Topic: combinatorics   Node: cb543b2cfe5a

Provenance: helper lemma. IN-3515, OP-4566, arXiv:1801.05471 Conjecture 3. Coloring and parity restrictions on the deletion rows in raw-products.md and power-rows.md. Experiments 92721, 92722, 92734, 92740, 93597.

Subtract twice the reflected cut gap of two intersecting color classes from the first power gap of their union. The residual increases after every deletion on a six-site example. On seven sites the increase can exceed the loss of one cut gap. A five-site example has nine first-layer rows for four high tops, with only three rows containing a high red win. For a six-site rank-two family deleting bit four gives 25 rows and eleven inclusion columns. For every nonzero parity mask on the five remaining sites, in each of characteristics two and three one class admits a nonzero column relation.
-/

set_option maxRecDepth 6500
set_option maxHeartbeats 3500000

namespace Retain.Colour
open Retain.Omissions Retain.Transfer Retain.Excess

def generated (n : ℕ) (edges : List ℕ) : ℕ :=
  edges.foldl (fun w x => w ||| cone n x) 0

def inter (n a b : ℕ) : Prop :=
  expand n a = a ∧ expand n b = b ∧ pair n a a = 0 ∧ pair n b b = 0 ∧ pair n a b ≠ 0
instance (n a b : ℕ) : Decidable (inter n a b) := by unfold inter; infer_instance

def residual (n a b : ℕ) : ℤ := eta n (a ||| b) - 2 * gap n a b

def sixA := generated 6 [33,50,25,42,3]
def sixB := generated 6 [56,20,12,26,38]
def sevenA := generated 7 [65,80,96,72,57]
def sevenB := generated 7 [80,68,22,53,28]

end Retain.Colour

namespace Retain.Colour
open Retain.Omissions Retain.Transfer

/-- Layer one at rank two, with low and high section truth tables a and b. -/
def layerRows (n a b : ℕ) : ℕ :=
  let d := fill n a b
  let e := fill n a a
  b &&& (full n ^^^ (pair n a d ||| (pair n b d &&& (full n ^^^ pair n a e))))

def red := generated 5 [20,6]
def blue := generated 5 [24,17,9]
def lowSection := sectionAt 5 (red ||| blue) 3 0
def highSection := sectionAt 5 (red ||| blue) 3 1
def highRed := sectionAt 5 red 3 1
def colouredRows := layerRows 4 lowSection highSection
end Retain.Colour

namespace Retain.Colour
open Retain.Omissions Retain.Transfer

def parityGame := generated 6 [35,38,18,12,20,24,40,9,37]
def parityLow := sectionAt 6 parityGame 4 0
def parityHigh := sectionAt 6 parityGame 4 1
def parityRows := layerRows 5 parityLow parityHigh
def parityCols := rev 5 (pair 5 parityLow parityHigh)

/-- A class and two disjoint sets of columns carrying coefficients +1 and -1. -/
def ternaryData : List (ℕ × ℕ × ℕ) :=
  [(0,2,0),(0,4,0),(0,4,2),(0,16,0),(0,16,2),(0,16,4),(0,16,14),
   (0,256,0),(0,256,2),(0,40,2),(0,256,14),(0,40,2),(0,256,50),(0,277,0),
   (0,279,0),(0,65536,0),(0,65536,2),(0,65536,4),(0,65536,14),(0,65536,16),
   (0,65536,50),(0,327684,16),(0,327684,50),(0,65536,256),(0,196610,256),
   (0,327684,256),(1,1310722,65576),(0,1114128,256),(1,1310722,65576),
   (0,65813,0),(0,196887,0)]

def binaryCols (t : ℕ) : ℕ :=
  (List.range 5).foldl (fun s i => if t.testBit i then s ||| (1 <<< (1 <<< i)) else s) 0

/-- The row at x is the indicator of submasks of x, restricted to the columns.
The parity of t intersect x uses at most five bits, so pop 3 suffices. -/
def annihilates (p t rs cs : ℕ) (data : ℕ × ℕ × ℕ) : Bool :=
  let (a,h,g) := data
  decide (a < 2) && (h ||| g) != 0 && (h &&& g) == 0 && ((h ||| g) &&& cs) == (h ||| g) &&
    (List.range 32).all fun x =>
      let down := rev 5 (cone 5 (31 ^^^ x))
      !(rs.testBit x) || pop 3 (x &&& t) % 2 != a ||
        pop 5 (h &&& down) % p == pop 5 (g &&& down) % p

def parityTest (i : ℕ) : Bool :=
  annihilates 2 (i+1) parityRows parityCols (0,binaryCols (i+1),0) &&
  annihilates 3 (i+1) parityRows parityCols (ternaryData[i]?.getD (0,0,0))
end Retain.Colour

open Retain.Colour Retain.Transfer Retain.Excess Retain.Omissions in
/-- Subtract twice the reflected cut gap of two intersecting color classes from the first power gap of their union. The residual increases after every deletion on a six-site example. On seven sites the increase can exceed the loss of one cut gap. A five-site example has nine first-layer rows for four high tops, with only three rows containing a high red win. For a six-site rank-two family deleting bit four gives 25 rows and eleven inclusion columns. For every nonzero parity mask on the five remaining sites, in each of characteristics two and three one class admits a nonzero column relation. -/
theorem matching_retention_colour_and_parity_obstructions :
    ((inter 6 sixA sixB ∧ eta 6 (sixA ||| sixB) = 7 ∧ gap 6 sixA sixB = 3 ∧
        ∀ i : Fin 6, residual 6 sixA sixB <
          residual 5 (sectionAt 6 sixA i.val 0) (sectionAt 6 sixB i.val 0)) ∧
      (inter 7 sevenA sevenB ∧ eta 7 (sevenA ||| sevenB) = 8 ∧ gap 7 sevenA sevenB = 3 ∧
        let a := sectionAt 7 sevenA 0 0
        let b := sectionAt 7 sevenB 0 0
        eta 6 (a ||| b) = 6 ∧ gap 6 a b = 0 ∧
        gap 7 sevenA sevenB - gap 6 a b < residual 6 a b - residual 7 sevenA sevenB)) ∧
    (inter 5 red blue ∧ pop 4 (pair 4 lowSection highSection) = 4 ∧
      pop 4 colouredRows = 9 ∧ pop 4 (colouredRows &&& highRed) = 3) ∧
    (parityGame &&& fill 6 parityGame parityGame = parityGame ∧
      pair 6 parityGame parityGame ≠ 0 ∧
      pop 5 parityRows = 25 ∧ pop 5 parityCols = 11 ∧
      ∀ i : Fin 31, parityTest i.val = true) := by
  refine ⟨?_,?_,?_⟩
  · refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel
  · refine ⟨?_,?_,?_,?_,?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · intro i
      fin_cases i <;> decide +kernel
