import AFTD.Prelude

/-!
# word_insert_gaps_loop

Topic: combinatorics   Node: 589a46600aa0

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3

Auxiliary recursive function inserting word u at gaps where cond holds and word v otherwise along the characters of a word starting at index i.
-/

/-- Auxiliary loop for inserting words into gaps of a list. -/
def word_insert_gaps_loop {α : Type*} (cond : ℕ → Bool) (u v : List α) : ℕ → List α → List α
| i, [] => if cond i then u else v
| i, c :: cs => (if cond i then u else v) ++ [c] ++ word_insert_gaps_loop cond u v (i + 1) cs
