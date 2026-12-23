import AFTD.Prelude

/-!
# mms_pair_orientation

Topic: fair_division   Node: 311ec3cd5fc7

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A family of sets admits a direction relation on disjoint pairs. At least one direction is present on each disjoint pair, and two incoming neighbors disjoint from the target always intersect one another. This forces the three edges of each triangle to be cyclic.
-/

def mms_pair_orientation {α : Type} (F : Finset α → Prop) : Prop :=
  ∃ H : Finset α → Finset α → Prop,
    (∀ P Q, F P → F Q → Disjoint P Q → H P Q ∨ H Q P) ∧
    ∀ P Q T, F P → F Q → F T → Disjoint P T → Disjoint Q T →
      H P T → H Q T → ¬ Disjoint P Q
