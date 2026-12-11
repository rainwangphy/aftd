import AFTD.Prelude
import AFTD.Kb.Tcs.WordInsertGapsLoop

/-!
# word_insert_gaps

Topic: combinatorics   Node: 1a1fe382acac

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3

The word P_K(u, v) obtained by inserting u in gaps satisfying cond and v in all other gaps around letters of w, starting at gap 0.
-/

/-- Inserts word u at gaps where cond holds and word v at all other gaps around letters of w. -/
def word_insert_gaps {α : Type*} (cond : ℕ → Bool) (u v : List α) (w : List α) : List α := word_insert_gaps_loop cond u v 0 w
