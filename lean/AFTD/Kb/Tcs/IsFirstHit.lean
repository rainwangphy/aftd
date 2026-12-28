import AFTD.Prelude

/-!
# is_first_hit

Topic: combinatorics   Node: d86cfc77fe83

Provenance: formalization of a published result. Source: arXiv:2612.33153 Sec. 2

A binary word w has its first occurrence at the very end of sequence s, meaning w is a suffix of s and does not appear in any shorter prefix.
-/

/-- A binary word has its first occurrence at the very end of sequence s. -/
def is_first_hit (w s : List Bool) : Prop :=
  w <:+ s ∧ ∀ k < s.length, ¬ (w <:+: s.take k)
