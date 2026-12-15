import AFTD.Prelude

/-!
# triple_block_minimum

Topic: graphs   Node: 4f3ac653b036

Provenance: formalization of a published result. Source: scout/2612-00371-beyond-the-first-two-choice-number-thresholds-of-complete-b.md

The three-block minimal-transversal weight candidate minimum at integer deficit d, defined as the infimum of (19/27)^a * (13/27)^b * (1/3)^c over all triples of non-negative integers (a, b, c) satisfying a + 2*b + 3*c = d.
-/

/-- Candidate minimum transversal weight for triples at deficit d. -/
noncomputable def triple_block_minimum (d : ℕ) : ℝ := sInf {x : ℝ | ∃ a b c : ℕ, a + 2 * b + 3 * c = d ∧
    x = (19 / 27 : ℝ) ^ a * (13 / 27 : ℝ) ^ b * (1 / 3 : ℝ) ^ c}
