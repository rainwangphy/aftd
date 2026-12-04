import AFTD.Prelude

/-!
# seven_list_deletion_mask_certificate_0

Topic: combinatorics   Node: c5348f6d1ffc

Provenance: helper lemma. Finite support certificates toward arXiv:2612.00371, Conjecture 8.2.

For seven specified one- or two-list deletions of the explicit seven-list support pattern, the listed minimal masks are exhaustive, checked in 128-mask chunks.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace DeletionCert1521S0

def supports : List Nat := [42,25,76,7,82,97,52,116,105,29]
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def coverage (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z ||| supports[i]! else z) 0
def covers (active bits : Nat) : Bool := (active &&& coverage bits) == active
def minimal (active bits : Nat) : Bool :=
  covers active bits && (List.range 10).all (fun i => !(member bits i) || !(covers active (bits - 2^i)))
def maskPart (start count : Nat) : List Nat :=
  ((List.range count).map (fun x => start + x)).filter (minimal 127)


def deletionMaskPart (active start count : Nat) : List Nat :=
  ((List.range count).map (fun x => start + x)).filter (minimal active)


end DeletionCert1521S0

theorem seven_list_deletion_mask_certificate_0 :
    (DeletionCert1521S0.deletionMaskPart 126 0 128 = [7, 21, 25, 42, 52, 69, 76, 81, 82, 84, 97]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 128 128 = [129, 138, 140, 146, 148]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 256 128 = [266, 276, 280, 321, 328, 336]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 384 128 = [392, 400]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 512 128 = [517, 529, 545, 552, 560, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 640 128 = [648, 656]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 768 128 = [769, 776, 784]) ∧
    (DeletionCert1521S0.deletionMaskPart 126 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 125 0 128 = [7, 25, 38, 42, 52, 70, 76, 82, 97, 98, 100]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 128 128 = [130, 137, 140, 161, 164]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 256 128 = [262, 266, 276, 280, 320]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 384 128 = [384]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 512 128 = [517, 529, 544, 580, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 640 128 = [640]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 768 128 = [768]) ∧
    (DeletionCert1521S0.deletionMaskPart 125 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 123 0 128 = [7, 19, 25, 35, 42, 49, 50, 52, 76, 82, 97]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 128 128 = [131, 137, 138, 140, 146, 161]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 256 128 = [259, 266, 272, 321, 328]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 384 128 = [385, 392]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 512 128 = [517, 529, 545, 552, 560, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 640 128 = [641, 648, 656]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 768 128 = [769, 776]) ∧
    (DeletionCert1521S0.deletionMaskPart 123 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 119 0 128 = [7, 25, 42, 52, 56, 76, 82, 88, 97, 104, 112]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 128 128 = [131, 136, 146, 161, 176]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 256 128 = [266, 276, 280, 321, 328, 336]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 384 128 = [385, 400]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 512 128 = [517, 529, 545, 552, 560, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 640 128 = [641, 656]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 768 128 = [769, 776, 784]) ∧
    (DeletionCert1521S0.deletionMaskPart 119 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 111 0 128 = [7, 13, 25, 37, 41, 42, 44, 52, 76, 82, 97]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 128 128 = [131, 137, 138, 140, 146, 161]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 256 128 = [261, 264, 276, 321, 336]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 384 128 = [385, 400]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 512 128 = [517, 529, 545, 552, 560, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 640 128 = [641, 648, 656]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 768 128 = [769, 784]) ∧
    (DeletionCert1521S0.deletionMaskPart 111 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 95 0 128 = [7, 14, 22, 25, 26, 28, 42, 52, 76, 82, 97]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 128 128 = [131, 137, 138, 140, 146, 161]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 256 128 = [266, 276, 280, 321, 328, 336]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 384 128 = [385, 392, 400]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 512 128 = [517, 524, 528, 545, 552]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 640 128 = [641, 648]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 768 128 = [769, 776]) ∧
    (DeletionCert1521S0.deletionMaskPart 95 896 128 = []) ∧
    (DeletionCert1521S0.deletionMaskPart 63 0 128 = [7, 11, 25, 42, 52, 67, 73, 74, 76, 82, 97]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 128 128 = [131, 137, 138, 140, 146, 161]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 256 128 = [266, 276, 280, 321, 328, 336]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 384 128 = [385, 392, 400]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 512 128 = [513, 552, 560, 584, 592]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 640 128 = [648, 656]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 768 128 = [776, 784]) ∧
    (DeletionCert1521S0.deletionMaskPart 63 896 128 = []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
