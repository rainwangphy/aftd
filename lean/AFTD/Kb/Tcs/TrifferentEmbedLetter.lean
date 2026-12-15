import AFTD.Prelude

/-!
# trifferent_embed_letter

Topic: combinatorics   Node: 761f8af37f97

Provenance: formalization of a published result. Source: arXiv:2612.20309, Section 2.2, Eq. (19)

The embedding of the ternary alphabet Fin 3 into Fin 2 → ZMod 2, defined by mapping 0 to ![1, 0], 1 to ![0, 1], and 2 to ![1, 1].
-/

/-- Embedding of ternary characters into the three nonzero vectors of (Fin 2 → ZMod 2). -/
def trifferent_embed_letter : Fin 3 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1]]
