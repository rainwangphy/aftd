import AFTD.Prelude

/-!
# two_direct_edges_sharp_bound_iff_two_units_surplus

Topic: graphs   Node: 829975b349d3

Provenance: helper lemma.

When there are h noncubic vertices, t cubic vertices and exactly two noncubic-to-noncubic edges, the sharp edge bound is equivalent to the known incidence bound having at least two units of surplus.
-/

theorem two_direct_edges_sharp_bound_iff_two_units_surplus (h t : ℕ) (hh : 1 ≤ h) : 15 * (h + t - 1) ≤ 7 * (3 * t + 2) ↔ 5 * (h - 1) + 2 ≤ 2 * t + 6 := by omega
