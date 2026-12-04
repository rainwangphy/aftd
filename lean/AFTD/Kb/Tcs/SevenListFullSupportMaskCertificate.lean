import AFTD.Prelude

/-!
# seven_list_full_support_mask_certificate

Topic: combinatorics   Node: de7a051afc6b

Provenance: helper lemma. Finite support certificate toward the two-list obstruction for arXiv:2612.00371, Conjecture 8.2.

For the seven-list support pattern, exhaustive kernel evaluation gives the listed minimal support masks in each of the eight consecutive blocks covering all 1024 masks.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace SupportCert1521

def supports : List Nat := [42,25,76,7,82,97,52,116,105,29]
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def coverage (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z ||| supports[i]! else z) 0
def covers (active bits : Nat) : Bool := (active &&& coverage bits) == active
def minimal (active bits : Nat) : Bool :=
  covers active bits && (List.range 10).all (fun i => !(member bits i) || !(covers active (bits - 2^i)))
def maskPart (start count : Nat) : List Nat :=
  ((List.range count).map (fun x => start + x)).filter (minimal 127)


end SupportCert1521

theorem seven_list_full_support_mask_certificate :
    (SupportCert1521.maskPart 0 128 = [7,25,42,52,76,82,97]) ∧
    (SupportCert1521.maskPart 128 128 = [131, 137, 138, 140, 146, 161]) ∧
    (SupportCert1521.maskPart 256 128 = [266, 276, 280, 321, 328, 336]) ∧
    (SupportCert1521.maskPart 384 128 = [385, 392, 400]) ∧
    (SupportCert1521.maskPart 512 128 = [517, 529, 545, 552, 560, 592]) ∧
    (SupportCert1521.maskPart 640 128 = [641, 648, 656]) ∧
    (SupportCert1521.maskPart 768 128 = [769, 776, 784]) ∧
    (SupportCert1521.maskPart 896 128 = []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
