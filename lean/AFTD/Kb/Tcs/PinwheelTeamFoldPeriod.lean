import AFTD.Prelude

/-!
# pinwheel_team_fold_period

Topic: algorithms   Node: e44bf5269519

Provenance: formalization of a published result. Source: Folding construction in arXiv:2612.00099, Lemma 5.1; exact checks 48316 and 48317.

For natural inputs a, x, b in this order, return (b * (a - x) + a - 1) / a using natural subtraction and natural-number division; for 0 < x < a this is the ceiling of b(a−x)/a.
-/

def pinwheel_team_fold_period (a x b : ℕ) : ℕ := (b * (a-x) + a - 1) / a
