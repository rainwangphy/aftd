import AFTD.Prelude

/-!
# seven_list_deletion_mask_certificate_1

Topic: combinatorics   Node: 7ee16cef1ea2

Provenance: helper lemma. Finite support certificates toward arXiv:2612.00371, Conjecture 8.2.

For seven specified one- or two-list deletions of the explicit seven-list support pattern, the listed minimal masks are exhaustive, checked in 128-mask chunks.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace DeletionCert1521S1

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


end DeletionCert1521S1

theorem seven_list_deletion_mask_certificate_1 :
    (DeletionCert1521S1.deletionMaskPart 124 0 128 = [7, 21, 25, 38, 42, 52, 68, 81, 82, 97, 98]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 128 128 = [129, 130, 132]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 256 128 = [262, 266, 276, 280, 320]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 384 128 = [384]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 512 128 = [517, 529, 544, 592]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 640 128 = [640]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 768 128 = [768]) ∧
    (DeletionCert1521S1.deletionMaskPart 124 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 122 0 128 = [7, 17, 35, 42, 50, 52, 69, 76, 82, 84, 97]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 128 128 = [129, 138, 140, 146, 148]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 256 128 = [259, 266, 272, 321, 328]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 384 128 = [392]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 512 128 = [517, 545, 552, 560, 592]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 640 128 = [648, 656]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 768 128 = [769, 776]) ∧
    (DeletionCert1521S1.deletionMaskPart 122 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 118 0 128 = [7, 21, 25, 42, 52, 56, 69, 76, 80, 97, 104]) ∧
    (DeletionCert1521S1.deletionMaskPart 118 128 128 = [129, 136, 144]) ∧
    (DeletionCert1521S1.deletionMaskPart 118 256 128 = [266, 276, 280, 321, 328]) ∧
    (DeletionCert1521S1.deletionMaskPart 118 384 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 118 512 128 = [517, 529, 545, 552, 560]) ∧
    (DeletionCert1521S1.deletionMaskPart 118 640 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 118 768 128 = [769, 776, 784]) ∧
    (DeletionCert1521S1.deletionMaskPart 118 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 110 0 128 = [5, 25, 41, 42, 44, 52, 76, 81, 82, 84, 97]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 128 128 = [129, 138, 140, 146, 148]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 256 128 = [264, 276, 321, 336]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 384 128 = [400]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 512 128 = [529, 545, 552, 560, 592]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 640 128 = [648, 656]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 768 128 = [769, 784]) ∧
    (DeletionCert1521S1.deletionMaskPart 110 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 94 0 128 = [7, 14, 20, 25, 26, 42, 69, 76, 81, 82, 97]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 128 128 = [129, 138, 140, 146]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 256 128 = [266, 280, 321, 328, 336]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 384 128 = [392, 400]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 512 128 = [517, 524, 528, 545, 552]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 640 128 = [648]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 768 128 = [769, 776]) ∧
    (DeletionCert1521S1.deletionMaskPart 94 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 62 0 128 = [7, 11, 21, 25, 42, 52, 65, 74, 76, 82, 84]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 128 128 = [129, 138, 140, 146, 148]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 256 128 = [266, 276, 280, 328, 336]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 384 128 = [392, 400]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 512 128 = [513, 552, 560, 584, 592]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 640 128 = [648, 656]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 768 128 = [776, 784]) ∧
    (DeletionCert1521S1.deletionMaskPart 62 896 128 = []) ∧
    (DeletionCert1521S1.deletionMaskPart 121 0 128 = [7, 19, 25, 34, 49, 52, 70, 76, 82, 97, 100]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 128 128 = [130, 137, 140, 161, 164]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 256 128 = [258, 272, 320]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 384 128 = [384]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 512 128 = [517, 529, 544, 580, 592]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 640 128 = [640]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 768 128 = [768]) ∧
    (DeletionCert1521S1.deletionMaskPart 121 896 128 = []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
