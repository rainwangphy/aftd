import AFTD.Prelude

/-!
# seven_list_deletion_weight_certificate_0

Topic: combinatorics   Node: 0b7ffcabca72

Provenance: helper lemma. Finite support-weight certificates toward arXiv:2612.00371, Conjecture 8.2.

For seven specified deletion profiles of the seven-list support pattern, every listed minimal mask has at most three classes and the listed 18-cubed-denominator weight numerators are exact.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace DeletionWeight1521S0
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def multiplicities : List Nat := [6,5,5,6,6,5,5,1,1,1]
def maskSize (bits : Nat) : Nat := ((List.range 10).filter (member bits)).length
def maskMultiplicity (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z * multiplicities[i]! else z) 1
def scaledWeight (bits : Nat) : Nat := maskMultiplicity bits * 18 ^ (3 - maskSize bits)


def masks_0 : List Nat := [7, 21, 25, 42, 52, 69, 76, 81, 82, 84, 97, 129, 138, 140, 146, 148, 266, 276, 280, 321, 328, 336, 392, 400, 517, 529, 545, 552, 560, 592, 648, 656, 769, 776, 784]
def masks_1 : List Nat := [7, 25, 38, 42, 52, 70, 76, 82, 97, 98, 100, 130, 137, 140, 161, 164, 262, 266, 276, 280, 320, 384, 517, 529, 544, 580, 592, 640, 768]
def masks_2 : List Nat := [7, 19, 25, 35, 42, 49, 50, 52, 76, 82, 97, 131, 137, 138, 140, 146, 161, 259, 266, 272, 321, 328, 385, 392, 517, 529, 545, 552, 560, 592, 641, 648, 656, 769, 776]
def masks_3 : List Nat := [7, 25, 42, 52, 56, 76, 82, 88, 97, 104, 112, 131, 136, 146, 161, 176, 266, 276, 280, 321, 328, 336, 385, 400, 517, 529, 545, 552, 560, 592, 641, 656, 769, 776, 784]
def masks_4 : List Nat := [7, 13, 25, 37, 41, 42, 44, 52, 76, 82, 97, 131, 137, 138, 140, 146, 161, 261, 264, 276, 321, 336, 385, 400, 517, 529, 545, 552, 560, 592, 641, 648, 656, 769, 784]
def masks_5 : List Nat := [7, 14, 22, 25, 26, 28, 42, 52, 76, 82, 97, 131, 137, 138, 140, 146, 161, 266, 276, 280, 321, 328, 336, 385, 392, 400, 517, 524, 528, 545, 552, 641, 648, 769, 776]
def masks_6 : List Nat := [7, 11, 25, 42, 52, 67, 73, 74, 76, 82, 97, 131, 137, 138, 140, 146, 161, 266, 276, 280, 321, 328, 336, 385, 392, 400, 513, 552, 560, 584, 592, 648, 656, 776, 784]
end DeletionWeight1521S0

theorem seven_list_deletion_weight_certificate_0 :
    (DeletionWeight1521S0.masks_0.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_0.map DeletionWeight1521S0.scaledWeight).sum = 2418) ∧
    (DeletionWeight1521S0.masks_1.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_1.map DeletionWeight1521S0.scaledWeight).sum = 2303) ∧
    (DeletionWeight1521S0.masks_2.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_2.map DeletionWeight1521S0.scaledWeight).sum = 2418) ∧
    (DeletionWeight1521S0.masks_3.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_3.map DeletionWeight1521S0.scaledWeight).sum = 2418) ∧
    (DeletionWeight1521S0.masks_4.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_4.map DeletionWeight1521S0.scaledWeight).sum = 2418) ∧
    (DeletionWeight1521S0.masks_5.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_5.map DeletionWeight1521S0.scaledWeight).sum = 2418) ∧
    (DeletionWeight1521S0.masks_6.all (fun bits => decide (DeletionWeight1521S0.maskSize bits ≤ 3)) = true) ∧
    ((DeletionWeight1521S0.masks_6.map DeletionWeight1521S0.scaledWeight).sum = 2418) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
