import AFTD.Prelude

/-!
# mms_basin

Topic: fair_division   Node: 99949e8f1f71

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

The basin of a label i consists of labels whose forward orbit under f reaches i, including i itself.
-/

noncomputable def mms_basin {n : ℕ} (f : Fin n → Fin n) (i : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun j => ∃ k : ℕ, f^[k] j = i
