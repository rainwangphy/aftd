import AFTD.Prelude

/-!
# mms_cut_blocks

Topic: fair_division   Node: 9a1c75ebb9ab

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For each type, d pairwise disjoint classes are given. For every class and every cut of it, at least one side is a win for that type.
-/

def mms_cut_blocks {α ι : Type} [DecidableEq α] {d : ℕ} (W : ι → Finset α → Prop)
    (C : ι → Fin d → Finset α) : Prop :=
  ∀ i, Pairwise (fun j k => Disjoint (C i j) (C i k)) ∧
    ∀ j S, W i (C i j ∩ S) ∨ W i (C i j \ S)
