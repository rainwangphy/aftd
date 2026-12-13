import AFTD.Prelude

/-!
# pruning_list_site

Topic: graphs   Node: 71c106acb0c0

Provenance: helper lemma. Helper serving OP-3543: the attachment order of the conjecture's list construction.

pruning_list_site D c i, for natural numbers D, c, i, is (i / c) / 2 + 1 if (i / c) % 2 = 0, and D - (i / c + 1) / 2 otherwise (natural division and truncated subtraction). In words: the internal vertices 1, ..., D - 1 of a path 0, ..., D are ordered by increasing (min(j, D - j), j), that is 1, D - 1, 2, D - 2, ..., and the i-th attached root (i = 0, 1, ...) goes to the (i / c)-th of them, c roots per site.
-/

/-- Site on the path 0..D of the i-th attached root, c roots per site, sites in the order 1, D-1, 2, D-2, ... -/
def pruning_list_site (D c i : ℕ) : ℕ := if (i / c) % 2 = 0 then (i / c) / 2 + 1 else D - (i / c + 1) / 2
