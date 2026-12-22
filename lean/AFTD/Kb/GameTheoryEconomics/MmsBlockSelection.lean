import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_block_selection

Topic: fair_division   Node: d28d4d0e78c2

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Each of n agents partitions the goods into n classes with one monotone self-dual winning rule per class. Some complete allocation gives every agent a bundle winning for at least one of their own classes.
-/

def mms_block_selection (n : ℕ) : Prop :=
  ∀ (m : ℕ) (P : Fin n → Fin m → Fin n) (W : Fin n → Fin n → Finset (Fin m) → Prop),
    (∀ i j, mms_self_dual (bundle_of (P i) j) (W i j)) →
      ∃ σ : Fin m → Fin n, ∀ i, ∃ j, W i j (bundle_of σ i)
