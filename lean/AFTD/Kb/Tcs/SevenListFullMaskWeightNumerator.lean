import AFTD.Prelude

/-!
# seven_list_full_mask_weight_numerator

Topic: combinatorics   Node: ae79af7e7deb

Provenance: helper lemma. Exact support certificate toward arXiv:2612.00371, Conjecture 8.2.

Every listed full-family minimal support mask has at most three classes, and its multiplicity-weighted count over all listed masks has numerator 1728 over denominator 18 cubed.
-/

set_option maxHeartbeats 3000000
namespace SupportWeightCert1521
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1

def multiplicities : List Nat := [6,5,5,6,6,5,5,1,1,1]
def fullMasks : List Nat := [7,25,42,52,76,82,97,131,137,138,140,146,161,266,276,280,321,328,336,385,392,400,517,529,545,552,560,592,641,648,656,769,776,784]
def maskSize (bits : Nat) : Nat := ((List.range 10).filter (member bits)).length
def maskMultiplicity (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z * multiplicities[i]! else z) 1
def scaledWeight (bits : Nat) : Nat := maskMultiplicity bits * 18 ^ (3 - maskSize bits)


end SupportWeightCert1521

theorem seven_list_full_mask_weight_numerator :
    (SupportWeightCert1521.fullMasks.all (fun bits => decide (SupportWeightCert1521.maskSize bits ≤ 3)) = true) ∧
    ((SupportWeightCert1521.fullMasks.map SupportWeightCert1521.scaledWeight).sum = 1728) := by
  constructor <;> decide
