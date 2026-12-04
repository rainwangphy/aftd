import AFTD.Prelude

/-!
# seven_list_deletion_weight_certificate_1

Topic: combinatorics   Node: f964935bf302

Provenance: helper lemma. Finite support-weight certificates toward arXiv:2612.00371, Conjecture 8.2.

For seven specified deletion profiles of the seven-list support pattern, every listed minimal mask has at most three classes and the listed 18-cubed-denominator weight numerators are exact.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace DeletionWeight1521S1
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def multiplicities : List Nat := [6,5,5,6,6,5,5,1,1,1]
def maskSize (bits : Nat) : Nat := ((List.range 10).filter (member bits)).length
def maskMultiplicity (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z * multiplicities[i]! else z) 1
def scaledWeight (bits : Nat) : Nat := maskMultiplicity bits * 18 ^ (3 - maskSize bits)


def masks_0_1 : List Nat := [7, 21, 25, 38, 42, 52, 68, 81, 82, 97, 98, 129, 130, 132, 262, 266, 276, 280, 320, 384, 517, 529, 544, 592, 640, 768]
def masks_0_2 : List Nat := [7, 17, 35, 42, 50, 52, 69, 76, 82, 84, 97, 129, 138, 140, 146, 148, 259, 266, 272, 321, 328, 392, 517, 545, 552, 560, 592, 648, 656, 769, 776]
def masks_0_3 : List Nat := [7, 21, 25, 42, 52, 56, 69, 76, 80, 97, 104, 129, 136, 144, 266, 276, 280, 321, 328, 517, 529, 545, 552, 560, 769, 776, 784]
def masks_0_4 : List Nat := [5, 25, 41, 42, 44, 52, 76, 81, 82, 84, 97, 129, 138, 140, 146, 148, 264, 276, 321, 336, 400, 529, 545, 552, 560, 592, 648, 656, 769, 784]
def masks_0_5 : List Nat := [7, 14, 20, 25, 26, 42, 69, 76, 81, 82, 97, 129, 138, 140, 146, 266, 280, 321, 328, 336, 392, 400, 517, 524, 528, 545, 552, 648, 769, 776]
def masks_0_6 : List Nat := [7, 11, 21, 25, 42, 52, 65, 74, 76, 82, 84, 129, 138, 140, 146, 148, 266, 276, 280, 328, 336, 392, 400, 513, 552, 560, 584, 592, 648, 656, 776, 784]
def masks_1_2 : List Nat := [7, 19, 25, 34, 49, 52, 70, 76, 82, 97, 100, 130, 137, 140, 161, 164, 258, 272, 320, 384, 517, 529, 544, 580, 592, 640, 768]
end DeletionWeight1521S1

theorem seven_list_deletion_weight_certificate_1 :
    (DeletionWeight1521S1.masks_0_1.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_1.map DeletionWeight1521S1.scaledWeight).sum = 2765) ∧
    (DeletionWeight1521S1.masks_0_2.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_2.map DeletionWeight1521S1.scaledWeight).sum = 2784) ∧
    (DeletionWeight1521S1.masks_0_3.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_3.map DeletionWeight1521S1.scaledWeight).sum = 2820) ∧
    (DeletionWeight1521S1.masks_0_4.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_4.map DeletionWeight1521S1.scaledWeight).sum = 2778) ∧
    (DeletionWeight1521S1.masks_0_5.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_5.map DeletionWeight1521S1.scaledWeight).sum = 2778) ∧
    (DeletionWeight1521S1.masks_0_6.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_0_6.map DeletionWeight1521S1.scaledWeight).sum = 2814) ∧
    (DeletionWeight1521S1.masks_1_2.all (fun bits => decide (DeletionWeight1521S1.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S1.masks_1_2.map DeletionWeight1521S1.scaledWeight).sum = 2790) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
