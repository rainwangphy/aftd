import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells

/-!
# bipartite_free_link_tile

Topic: graphs   Node: c5289c4c3392

Provenance: helper lemma. OP-3897, IN-3425. Alternating horizontal paths on partial tilings in the session 5 walk note. Original auxiliary reduction for arXiv:2612.27174 section 6.

A packing is a collection of cell-disjoint alternating rectangles of a Boolean matrix. Fix two rows a,b and a marked tile using both of them or neither. A step retains the mark and all current tiles using both or neither of these rows. It may delete other tiles, and optionally insert one disjoint from the retained tiles with at least three of the new positions previously uncovered (order the rows and columns to put any overlap at the first intersection). At most six true cells may remain uncovered after any step. A free cell is an uncovered position. Start with at most four free true cells. Suppose (a,p),(b,p),(b,q) are free with signs g, opposite g, g respectively, for either Boolean g. In row a the only free cell of sign g is in column p. In row b the only free cell of the opposite sign is also in column p. Then a finite path installs a tile on rows a,b with p as one of its columns. This applies to any adjacent pair of rows with the stated pin condition on a free simple octagon.
-/

open LinkSquare.Paving LinkSquare.Paving.Slide in
theorem bipartite_free_link_tile {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : Layout m n} {Z : Pane m n} {g : Bool} {a b : Fin m} {p q : Fin n}
    (ok : Lawful A L) (lim : uncovered A L ≤ 4) (pin : Z ∈ L)
    (pz : Both Z a b) (ht : Tight A L a b p g ∅)
    (ap : A a p = g) (bp : A b p = (!g)) (bq : A b q = g)
    (fap : FreeSite L a p) (fbp : FreeSite L b p) (fbq : FreeSite L b q) :
    ∃ G, Chain A Z a b L G ∧ ∃ u, (a,b,u,p) ∈ G ∨ (b,a,u,p) ∈ G := by
  simpa only [LinkSquare.Paving.Slide.Out, false_and, or_false] using LinkSquare.Paving.Slide.gain ok lim pin pz ht ap bp bq fap fbp fbq
