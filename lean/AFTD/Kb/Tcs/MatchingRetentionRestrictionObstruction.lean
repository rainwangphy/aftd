import AFTD.Prelude

/-!
# matching_retention_restriction_obstruction

Topic: combinatorics   Node: 30736da1a1d7

Provenance: helper lemma. IN-3305, OP-4566. Tests a proposed inductive way to bound the middle cuts of saturated rank-two hypergraphs from arXiv:1801.05471 Conjecture 3. Experiments 91044, 91052, 91063 and 91064.

In the explicit ten-site bit-mask family, every generator is nonempty and on the ground, and the two-packing family equals the complement of the reflected winning family. The number of top masks and the number of ordered cuts with a win on each side are 207 and 610. Restriction to the first eight sites gives 12 and 22 respectively. The latter is strictly less than twice the former, although after deleting any further single site the two counts are in exact ratio one to two.
-/

set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
namespace Retain.CycleSection

def edges : List ℕ :=
  [7, 14, 27, 29, 43, 45, 51, 56, 75, 83, 89, 90, 92, 106,
   117, 118, 139, 141, 147, 150, 153, 154, 181, 193, 230, 236, 240, 259,
   265, 268, 273, 274, 276, 280, 290, 293, 326, 330, 356, 392, 417, 420,
   452, 480, 517, 521, 531, 534, 538, 545, 564, 577, 578, 584, 596, 612,
   642, 648, 656, 676, 778, 804, 808, 836, 848, 864, 897, 900, 928]

def full (n : ℕ) : ℕ := (1 <<< (1 <<< n)) - 1

def low (n i : ℕ) : ℕ := full n / ((1 <<< (1 <<< i)) + 1)

def upper (e : ℕ) : ℕ :=
  (List.range 10).foldl (fun a i =>
    if e.testBit i then a &&& (low 10 i <<< (1 <<< i)) else a) (full 10)

def hits : ℕ := edges.foldl (fun a e => a ||| upper e) 0

def packed : ℕ := edges.foldl (fun a e => a ||| ((hits <<< e) &&& upper e)) 0

def rev (n x : ℕ) : ℕ :=
  (List.range n).foldl (fun a i =>
    ((a &&& low n i) <<< (1 <<< i)) ||| ((a >>> (1 <<< i)) &&& low n i)) x

def pop (n x : ℕ) : ℕ :=
  (List.range n).foldl (fun a i =>
    (a &&& low n i) + ((a >>> (1 <<< i)) &&& low n i)) x

def middle (n : ℕ) : ℕ :=
  let h := hits &&& full n
  pop n (h &&& rev n h)

def tops (n : ℕ) : ℕ := pop n (packed &&& full n)

def balanced (i : ℕ) : Prop :=
  let h := hits &&& low 8 i
  pop 8 (h &&& (rev 8 h >>> (1 <<< i))) = 2 * pop 8 (packed &&& low 8 i)

end Retain.CycleSection

open Retain.CycleSection in
theorem matching_retention_restriction_obstruction :
    (∀ a ∈ edges, 0 < a ∧ a < 1024) ∧
    packed = full 10 - rev 10 hits ∧
    tops 10 = 207 ∧ middle 10 = 610 ∧
    tops 8 = 12 ∧ middle 8 = 22 ∧ middle 8 < 2 * tops 8 ∧
    ∀ i : Fin 8, balanced i.val := by
  have ht : tops 8 = 12 := by decide +kernel
  have hm : middle 8 = 22 := by decide +kernel
  refine ⟨?_,?_,?_,?_,ht,hm,?_,?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [hm,ht]
    decide
  · unfold balanced
    decide +kernel
