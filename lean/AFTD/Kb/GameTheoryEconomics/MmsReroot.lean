import AFTD.Prelude

/-!
# mms_reroot

Topic: fair_division   Node: 033dd322b0d1

Provenance: helper lemma. Step towards subadditive_half_mms (OP-4106), classwise reduction motivated by arXiv:2612.31277, Appendix B and arXiv:2502.05141.

For a map f on n labels, rerooting at i swaps the outputs j and i in row j. The operation turns other fixed points into immediate predecessors of i and conversely.
-/

def mms_reroot {n : ℕ} (i : Fin n) (f : Fin n → Fin n) (j : Fin n) : Fin n := Equiv.swap j i (f j)
