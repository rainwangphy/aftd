import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# mms_block_score

Topic: fair_division   Node: b9e1c185c9b2

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

The empty set scores zero. A nonempty set scores three if it contains a whole class, two if it wins a class without containing one, and one otherwise.
-/

noncomputable def mms_block_score {m n : ℕ} (P : Fin m → Fin n)
    (W : Fin n → Finset (Fin m) → Prop) (S : Finset (Fin m)) : ℝ := by
  classical
  exact if S = ∅ then 0 else if ∃ j, bundle_of P j ⊆ S then 3 else if ∃ j, W j S then 2 else 1
