import AFTD.Prelude

/-!
# coloring_profile_sunflower_trace_bound

Topic: information   Node: 3e3e9ae6a84a

Provenance: formalization of a published result. Source: arXiv:2612.27023, Capacity and Reconstructibility of Coloring Channels, Section VI-A

For natural numbers t, c, a, n, coloring_profile_sunflower_trace_bound t c a n is the sum over j from 0 to n of a^j * (c - a)^(n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j).
-/

/-- The exact number of trace tuples for a uniform sunflower profile of t petals of size c with core size a at block length n. -/
def coloring_profile_sunflower_trace_bound (t c a n : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), a ^ j * (c - a) ^ (n - j) * Nat.choose (t * (j + 1) + n - j - 1) (n - j)
