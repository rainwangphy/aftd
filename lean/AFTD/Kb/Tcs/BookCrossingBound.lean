import AFTD.Prelude

/-!
# book_crossing_bound

Topic: graphs   Node: f95ae4dd6e11

Provenance: formalization of a published result. Source: arXiv:2612.44632 eq. (1)

The theoretical minimum crossing bound Z_k(n) of a k-page book drawing of the complete graph K_n is given by (1/2) * ∑_{j=1}^{⌊n/k⌋} (j - 1)(n - 1 - j)(n - kj).
-/

/-- The theoretical minimum number Z_k(n) of crossings in a k-page book drawing of K_n. -/
def book_crossing_bound (n k : ℕ) : ℕ := ∑ j ∈ Finset.Icc 1 (n / k), (j - 1) * (n - 1 - j) * (n - k * j) / 2
