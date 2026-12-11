import AFTD.Prelude

/-!
# word_gap_fill

Topic: combinatorics   Node: 8afac34b8157

Provenance: formalization of a published result. Source: arXiv:2612.14075, Section 3.3

The operation T_t(s) inserting word t in every gap of word s, including both ends, with T_t(ε) = t.
-/

/-- Operation T_t(s) inserting word t in every gap of word s. -/
def word_gap_fill {α : Type*} (t : List α) (s : List α) : List α := t ++ s.flatMap (fun c => [c] ++ t)
