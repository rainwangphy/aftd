import AFTD.Prelude

/-!
# bernoulli_word_prob

Topic: combinatorics   Node: 064fce0de2f8

Provenance: formalization of a published result. Source: arXiv:2612.33153 Sec. 1

The probability of generating a binary word s under independent Bernoulli trials with parameter p.
-/

/-- The probability of generating a binary word under Bernoulli trials with bias p. -/
def bernoulli_word_prob (p : ℝ) (s : List Bool) : ℝ :=
  p ^ (s.count true) * (1 - p) ^ (s.count false)
