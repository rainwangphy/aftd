import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceFlipAdjacent

/-!
# necklace_flip_adjacent_symm

Topic: fair_division   Node: 060682a8b669

Provenance: helper lemma. Sanity lemma for the definition necklace_flip_adjacent (flip graph of arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Section 4.7): the adjacency is symmetric.

Flip adjacency of bisections of a coloured necklace is symmetric: if B' is obtained from B by exchanging two beads of the same colour on opposite sides, then B is obtained from B' in the same way.
-/

theorem necklace_flip_adjacent_symm {n k : ℕ} (c : Fin n → Fin k) (B B' : Fin n → Bool)
    (h : necklace_flip_adjacent c B B') : necklace_flip_adjacent c B' B := by
  obtain ⟨i, j, hij, hc, hne, hi, hj, hrest⟩ := h
  refine ⟨i, j, hij, hc, ?_, ?_, ?_, fun l hl1 hl2 => (hrest l hl1 hl2).symm⟩
  · rw [hi, hj]; exact fun h => hne h.symm
  · rw [hj]
  · rw [hi]
