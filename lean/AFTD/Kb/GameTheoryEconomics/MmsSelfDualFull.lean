import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_self_dual_full

Topic: fair_division   Node: ecd5374303ff

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A monotone self-dual rule loses on the empty set and wins on its full class, which must be nonempty.
-/

theorem mms_self_dual_full {α : Type} [DecidableEq α] {C : Finset α} {W : Finset α → Prop}
    (h : mms_self_dual C W) : ¬ W ∅ ∧ W C ∧ C.Nonempty := by
  have he : W ∅ ↔ ¬ W C := by simpa using h.2 ∅
  have h0 : ¬ W ∅ := fun h' => (he.mp h') (h.1 _ _ (Finset.empty_subset _) h')
  have hc : W C := Classical.byContradiction fun hc => h0 (he.mpr hc)
  exact ⟨h0, hc, Finset.nonempty_iff_ne_empty.mpr (fun e => h0 (e ▸ hc))⟩
