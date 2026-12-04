import AFTD.Prelude

/-!
# seven_list_mask_set_cover_bridge

Topic: combinatorics   Node: 6321c5e309c1

Provenance: helper lemma. Finite support certificates toward arXiv:2612.00371, Conjecture 8.2.

For each ten-bit mask, bitwise coverage of the seven-list support pattern agrees with set-theoretic coverage, and clearing a present bit agrees with erasing that support class.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace SupportMaskBridge1521

def supports : List Nat := [42,25,76,7,82,97,52,116,105,29]
def member (bits i : Nat) : Bool := (bits / 2^i) % 2 == 1
def coverage (bits : Nat) : Nat :=
  (List.range 10).foldl (fun z i => if member bits i then z ||| supports[i]! else z) 0
def covers (active bits : Nat) : Bool := (active &&& coverage bits) == active
def minimal (active bits : Nat) : Bool :=
  covers active bits && (List.range 10).all (fun i => !(member bits i) || !(covers active (bits - 2^i)))
def maskPart (start count : Nat) : List Nat :=
  ((List.range count).map (fun x => start + x)).filter (minimal 127)


def decode (bits : Nat) : Finset (Fin 10) :=
  Finset.univ.filter (fun i => member bits i.val)
def supportSet (i : Fin 10) : Finset (Fin 7) :=
  Finset.univ.filter (fun j => member supports[i.val]! j.val)
def setCovers (active bits : Nat) : Prop :=
  ∀ j : Fin 7, member active j.val = true → ∃ i ∈ decode bits, j ∈ supportSet i

instance (active bits : Nat) : Decidable (setCovers active bits) := by
  unfold setCovers
  infer_instance


end SupportMaskBridge1521

theorem seven_list_mask_set_cover_bridge :
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (0+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (0+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (0+m.val) i.val = true → SupportMaskBridge1521.decode ((0+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (0+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (128+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (128+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (128+m.val) i.val = true → SupportMaskBridge1521.decode ((128+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (128+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (256+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (256+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (256+m.val) i.val = true → SupportMaskBridge1521.decode ((256+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (256+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (384+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (384+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (384+m.val) i.val = true → SupportMaskBridge1521.decode ((384+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (384+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (512+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (512+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (512+m.val) i.val = true → SupportMaskBridge1521.decode ((512+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (512+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (640+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (640+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (640+m.val) i.val = true → SupportMaskBridge1521.decode ((640+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (640+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (768+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (768+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (768+m.val) i.val = true → SupportMaskBridge1521.decode ((768+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (768+m.val)).erase i) ∧
    (∀ m : Fin 128, SupportMaskBridge1521.covers 127 (896+m.val) = true ↔ SupportMaskBridge1521.setCovers 127 (896+m.val)) ∧
    (∀ (m : Fin 128) (i : Fin 10), SupportMaskBridge1521.member (896+m.val) i.val = true → SupportMaskBridge1521.decode ((896+m.val) - 2^i.val) = (SupportMaskBridge1521.decode (896+m.val)).erase i) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide
