import AFTD.Prelude

/-!
# coloring_sunflower_max_trace_count

Topic: information   Node: 9d7fcc5ebc06

Provenance: formalization of a published result. Source: arXiv:2612.27023

For natural numbers t, c, and n, coloring_sunflower_max_trace_count t c n is defined as the supremum over a in the range 0 ≤ a < c of the sunflower trace count sum over j from 0 to n of a^j * (c - a)^(n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j).
-/

/-- The maximum sunflower trace count over all integer core sizes 0 ≤ a < c for given t, c, n. -/
def coloring_sunflower_max_trace_count (t c n : ℕ) : ℕ :=
  (Finset.range c).sup (fun a => ∑ j ∈ Finset.range (n + 1), a ^ j * (c - a) ^ (n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j))
