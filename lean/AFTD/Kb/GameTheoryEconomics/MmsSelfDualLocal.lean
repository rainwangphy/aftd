import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_self_dual_local

Topic: fair_division   Node: 96d2382270e4

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

A class rule is unaffected by goods outside its class.
-/

theorem mms_self_dual_local {α : Type} [DecidableEq α] {C : Finset α} {W : Finset α → Prop}
    (h : mms_self_dual C W) (S : Finset α) : W (C ∩ S) ↔ W S := by
  have e : C \ (C ∩ S) = C \ S := by ext x; simp
  exact (h.2 _).trans (by rw [e]; exact (h.2 S).symm)
