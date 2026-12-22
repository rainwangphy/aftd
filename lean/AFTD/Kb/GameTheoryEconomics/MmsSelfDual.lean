import AFTD.Prelude

/-!
# mms_self_dual

Topic: fair_division   Node: 22264baeb2bb

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A monotone winning rule on one class C. For every pool S exactly one of S and the part of C outside S wins. This makes the rule depend only on the intersection with C.
-/

def mms_self_dual {α : Type} [DecidableEq α] (C : Finset α) (W : Finset α → Prop) : Prop :=
  (∀ S T, S ⊆ T → W S → W T) ∧ ∀ S, W S ↔ ¬ W (C \ S)
