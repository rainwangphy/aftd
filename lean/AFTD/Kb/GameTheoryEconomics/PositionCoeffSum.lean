import AFTD.Prelude

/-!
# position_coeff_sum

Topic: equilibria   Node: 959008ee93b6

Provenance: formalization of a published result. Source: scout/2612-13182-the-price-of-anarchy-in-scheduling-games-under-mixed-spt-lp.md:345

For positive integers r and q, the position-coefficient sum G_r(q) is defined as the sum over t in [1, q] of (t + r - 1) / r.
-/

/-- Position-coefficient sum G_r(q) = ∑_{t=1}^q ⌈t/r⌉ on r identical machines. -/
def position_coeff_sum (r q : ℕ) : ℕ := ∑ t ∈ Finset.Icc 1 q, (t + r - 1) / r
