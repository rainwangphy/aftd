import AFTD.Prelude

/-!
# necklace_flip_adjacent

Topic: fair_division   Node: 3cea0497bd1b

Provenance: formalization of a published result. Source: arXiv:2612.09956 (Fair splitting of necklaces with valued beads), Section 4.7: two bisections are adjacent in the flip graph if they differ by a flip of two beads of the same colour.

Flip adjacency of bisections of a coloured open necklace. With n k : ℕ implicit, it takes, in this order, a colouring c : Fin n → Fin k of the n beads and two bisections B, B' : Fin n → Bool (B i is the side of bead i), and returns a Prop: there are two distinct beads i ≠ j of the same colour (c i = c j) lying on opposite sides in B (B i ≠ B j) such that B' is B with these two beads exchanged: B' i = B j, B' j = B i, and B' l = B l for every other bead l.
-/

def necklace_flip_adjacent {n k : ℕ} (c : Fin n → Fin k) (B B' : Fin n → Bool) : Prop := ∃ i j : Fin n, i ≠ j ∧ c i = c j ∧ B i ≠ B j ∧ B' i = B j ∧ B' j = B i ∧ ∀ l : Fin n, l ≠ i → l ≠ j → B' l = B l
