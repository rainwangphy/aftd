import AFTD.Prelude

/-!
# matching_retention_three_label_obstruction

Topic: combinatorics   Node: 929c4abea645

Provenance: helper lemma. IN-3305, OP-4566. A failed strengthening of the adaptive error method after two questions on a two-site edge. Experiments 90754, 90756, 90759 and 90762.

A nine-site saturated system of matching number two has the edge 384. Exposing its sites first using distinct balanced pairings leaves three nonempty allowed error families with sizes 64, 22 and 22. Each smaller family is contained in the large one. Outside each of its allowed masks there are disjoint witnesses of failure for the other two families. Nevertheless the following obstruction certificate holds. When a first or second query isolates a small candidate, with any earlier query hitting the large candidate alone, hitting the singleton leaves the unhit two with compatible completions. After two hits on the large candidate there are either more than 32 possible completions in total or every third query has more than 16 completions after hitting its singleton. Thus this opening fails even with adaptive sites.
-/

namespace Retain.ThreeLabels

-- Cyclic order of the seven residual sites. The marked sites are 128 and 256.
def sites : List ℕ := [1,2,8,16,64,32,4]

def lines : List ℕ := [13,19,38,56,74,84,97]

def links : List ℕ := [3,5,10,22,24,36,41,49,50,70,73,76,80,96]

def edges : List ℕ :=
  384 :: (lines ++ links.map (fun a => a + 128) ++ links.map (fun a => a + 256))

def loses (x : ℕ) : Bool :=
  !(edges.any fun a => (a &&& x) == a)

def outsideTwo (x : ℕ) : Bool :=
  edges.any fun a => ((a &&& x) == 0) && edges.any fun b => (b &&& (x ||| a)) == 0

-- Bit x records membership of mask x in the allowed family.
def large (x : ℕ) : Bool := (0x51115030713ff00371f3f57775fff : ℕ).testBit x

def small (x : ℕ) : Bool := (0x1170001010700171357 : ℕ).testBit x

def sections (x : ℕ) : Bool :=
  (large x == loses x) && (small x == loses (128 + x)) &&
  (small x == loses (256 + x)) && !(loses (384 + x))

-- Each small label is contained in the large one. Outside any allowed mask
-- for it, a line and the remainder witness failure of the other two labels.
def witnesses (x : ℕ) : Bool :=
  !(small x) || (large x && lines.any fun a =>
    ((a &&& x) == 0) && !(large a) && !(small (127 - (x ||| a))))

-- Earlier questions, if any, hit the large label alone. If the next bit v
-- hits a small label alone, the other two labels can still both survive.
-- The other small label uses x and the large label uses the rest except v.
def unhitPair (b v : ℕ) : Bool :=
  (List.range 128).any fun x =>
    ((x &&& (b ||| v)) == 0) && small x && large (127 - (x ||| v))

def firstTwo : Bool :=
  (0 :: sites).all fun b =>
    sites.all fun v => ((b &&& v) != 0) || unhitPair b v

-- Count extensions of the errors x by arbitrary unasked bits below k.
def extensions (d : ℕ → Bool) (asked : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if d x then 1 else 0
  | k+1, x =>
    if asked.testBit k then extensions d asked k x
    else extensions d asked k x + extensions d asked k (x + 2^k)

def overloadTwo (b : ℕ) : Bool :=
  decide (32 < extensions large b 7 b + 2 * extensions small b 7 0)

-- After two hits on the large label, hit the singleton again on v.
-- The singleton may be the large label or either of the two small labels.
def overloadThree (b v : ℕ) : Bool :=
  let a := b ||| v
  let s := extensions small a 7 0
  decide (16 < extensions large a 7 a + 2 * s) &&
  decide (16 < extensions large a 7 b + extensions small a 7 v + s)

def lastStep (b : ℕ) : Bool :=
  overloadTwo b || sites.all fun v => ((b &&& v) != 0) || overloadThree b v

def allOrders : Bool :=
  sites.all fun u => sites.all fun v => (u == v) || lastStep (u ||| v)

set_option maxHeartbeats 4000000 in
lemma saturated : ∀ i : Fin 512, loses i.val = outsideTwo i.val := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma residual : ∀ i : Fin 128, sections i.val = true ∧ witnesses i.val = true := by
  decide +kernel

set_option maxHeartbeats 1000000 in
lemma forced : firstTwo = true := by
  decide +kernel

set_option maxHeartbeats 2000000 in
lemma overload : allOrders = true := by
  decide +kernel

end Retain.ThreeLabels

open Retain.ThreeLabels in
theorem matching_retention_three_label_obstruction :
    (∀ a ∈ edges, 0 < a ∧ a < 512) ∧ 384 ∈ edges ∧
    (∀ i : Fin 512, loses i.val = outsideTwo i.val) ∧
    (∀ i : Fin 128, sections i.val = true ∧ witnesses i.val = true) ∧
    extensions large 0 7 0 = 64 ∧ extensions small 0 7 0 = 22 ∧
    firstTwo = true ∧ allOrders = true := by
  exact ⟨by decide +kernel, by decide +kernel, saturated, residual,
    by decide +kernel, by decide +kernel, forced, overload⟩
