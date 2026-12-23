import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsReroot

/-!
# mms_reroot_involutive

Topic: fair_division   Node: 62e8a67e40ac

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

Rerooting at the same index twice restores the map.
-/

theorem mms_reroot_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (mms_reroot i) := by
  intro f
  funext j
  simp [mms_reroot]
