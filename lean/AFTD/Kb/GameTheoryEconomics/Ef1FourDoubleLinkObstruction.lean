import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourLinkIncompatible
import AFTD.Kb.GameTheoryEconomics.Ef1FourPathObstruction

/-!
# ef1_four_double_link_obstruction

Topic: fair_division   Node: eb29916ff039

Provenance: helper lemma. Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. Obstruction to using two successive odd links at private bases with four common observers on OP-4560. No private items are moved or erased.

There exists a natural number encoding one common table of ranks on four fixed bases with three new and four old movable items. Ranks depend on the base, the subset of new items and whether the old items are absent, the correct singleton, or other. Both EfDouble.lower and EfDouble.upper are odd. With the old items in their own slots, the new items give the first count from favorite flags on the path cube. With no new items placed, the second counts favorite flags at one, two and three successive erasures of distinct old items. Each count tests for the three colors 0,1,2 in any order. For every pair i,j of initial destinations for the first two old items, EfDouble.allAt is true, meaning every full placement of all seven movable items starting with these two destinations fails EF1 for four identical observers. A comparison permits erasing one movable item in total.
-/

namespace EfDouble
open EfLink

/-- Entries at 24*s+8*k+b. Here b is the subset of the three new items,
and k is zero for no old item, one for just the originally assigned
old item, and two otherwise. -/
def val (r i s b : ℕ) : ℕ := (r >>> (7*(24*i+8*s+b))) % 128

/-- Upon erasing one old item a mixed bundle can become either empty
of old items or correct, depending on which old items it had. -/
def kind (i a : ℕ) : ℕ :=
  if a = 0 then 0 else if a = 1 <<< i then 1 else 2

abbrev Band := ℕ × ℕ × ℕ
def span (r i a b : ℕ) : Band :=
  let s := kind i a
  let raw := val r i s b
  let old := if a = 0 then raw else
    if a &&& (a-1) = 0 then val r i 0 b
    else if (a &&& (1 <<< i)) != 0 && ((a ^^^ (1 <<< i)) &&& ((a ^^^ (1 <<< i))-1)) == 0
      then val r i 1 b else raw
  let cut := fun t => if (b &&& t) == 0 then raw else val r i s (b-t)
  (raw,min (min raw old) (min (cut 1) (min (cut 2) (cut 4))),
    max (max raw old) (max (cut 1) (max (cut 2) (cut 4))))

def bad (x y : Band) : Bool :=
  Nat.blt x.2.2 y.1 && Nat.blt x.1 y.2.1

def misses (x y : Band) : Bool := bad x y || bad y x

def blocked (r : ℕ) (a b : Pos) : Bool :=
  let w := fun i => span r i (mask a i) (mask b i)
  misses (w 0) (w 1) || misses (w 0) (w 2) || misses (w 0) (w 3) ||
  misses (w 1) (w 2) || misses (w 1) (w 3) || misses (w 2) (w 3)

def allAt (r i j : ℕ) : Bool :=
  slots.all fun k => slots.all fun l => slots.all fun a => slots.all fun b => slots.all fun c =>
    blocked r (i,j,k,l) (a,b,c,4)

def fav (r : ℕ) (a b : Pos) : ℕ :=
  let w := fun i => val r i (kind i (mask a i)) (mask b i)
  let win := fun i j => if w i < w j then j else i
  win (win 0 1) (win 2 3)

def lower (r : ℕ) : ℕ :=
  let L := fun (u v w : ℕ) => fav r (0,1,2,3) (u,v,w,4)
  let H := EfPath.hit
  ([0,1].map fun a => ([1,2].map fun b => ([2,3].map fun c =>
    let f := L a b c
    H f (L 4 b c) (L 4 4 c) + H f (L 4 b c) (L 4 b 4) +
    H f (L a 4 c) (L 4 4 c) + H f (L a 4 c) (L a 4 4) +
    H f (L a b 4) (L 4 b 4) + H f (L a b 4) (L a 4 4)).sum).sum).sum

def upper (r : ℕ) : ℕ :=
  let L := fun u v w =>
    let f := fun i => if i = u ∨ i = v ∨ i = w then 4 else i
    fav r (f 0,f 1,f 2,f 3) (4,4,4,4)
  (slots.map fun a => (slots.map fun b => (slots.map fun c =>
    if a = b ∨ b = c ∨ a = c then 0 else
      EfPath.hit (L a 4 4) (L a b 4) (L a b c)).sum).sum).sum

def code : ℕ := 0xecdbb478edd3d14c9c426d123416b0e2cc813e6ae4e10c2f168980f4074d8534186c72ee4f914a209be50a5502560c0214c0449e4638e491858aa42050931a14694aa75244bab5abd8b36a73fb772eacbcb6f99

end EfDouble

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
open EfDouble in
theorem ef1_four_double_link_obstruction :
    ∃ r : ℕ, lower r % 2 = 1 ∧ upper r % 2 = 1 ∧
      ∀ i j : Fin 4, allAt r i.val j.val = true := by
  refine ⟨code, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel
