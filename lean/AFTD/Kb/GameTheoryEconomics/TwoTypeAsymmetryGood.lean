import AFTD.Prelude

/-!
# TwoTypeAsymmetryGood

Topic: fair_division   Node: ceef29a1afc0

Provenance: formalization of a published result. Source: arXiv:2612.06238, Section 2.1

An inductive type family TwoTypeAsymmetryGood (l : ℕ) with derived Fintype and DecidableEq instances, having six constructors: top_filler; intermediate_filler taking k : Fin l and idx : Fin (3 * 2^k.val); bottom_filler taking idx : Fin (2^l); average_item taking k : Fin (l + 1) and idx : Fin (3 * 2^k.val); small_item taking k : Fin (l + 1) and idx : Fin (2 * 2^k.val); and large_item taking k : Fin (l + 1) and idx : Fin (2^k.val).
-/

/-- Indivisible goods in the two-type fair division instance with parameter l. -/
inductive TwoTypeAsymmetryGood (l : ℕ) : Type where
  | top_filler : TwoTypeAsymmetryGood l
  | intermediate_filler (k : Fin l) (idx : Fin (3 * 2^k.val)) : TwoTypeAsymmetryGood l
  | bottom_filler (idx : Fin (2^l)) : TwoTypeAsymmetryGood l
  | average_item (k : Fin (l + 1)) (idx : Fin (3 * 2^k.val)) : TwoTypeAsymmetryGood l
  | small_item (k : Fin (l + 1)) (idx : Fin (2 * 2^k.val)) : TwoTypeAsymmetryGood l
  | large_item (k : Fin (l + 1)) (idx : Fin (2^k.val)) : TwoTypeAsymmetryGood l
deriving Fintype, DecidableEq
