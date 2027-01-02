import AFTD.Prelude
import AFTD.Kb.Tcs.PageEdgeWeight
import AFTD.Kb.Tcs.SinglePageCrossings

/-!
# single_page_crossing_lower_bound_iff_nat

Topic: graphs   Node: 522097a80df9

Provenance: helper lemma. folklore

The integer inequality cr(G) ≥ ∑_{f ∈ G} w_m(f) - n * binom(m + 1, 3) + 3 * binom(m + 2, 4) is equivalent over the natural numbers to ∑_{f ∈ G} w_m(f) + 3 * binom(m + 2, 4) ≤ cr(G) + n * binom(m + 1, 3).
-/

/-- Equivalence between the integer inequality and the rearranged natural-number inequality for the single-page crossing lower bound. -/
theorem single_page_crossing_lower_bound_iff_nat {n m : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (((∑ f ∈ G.edgeFinset, page_edge_weight n m f : ℕ) : ℤ) - (n : ℤ) * (Nat.choose (m + 1) 3 : ℤ) + 3 * (Nat.choose (m + 2) 4 : ℤ) ≤
      (single_page_crossings n G : ℤ)) ↔
    ((∑ f ∈ G.edgeFinset, page_edge_weight n m f) + 3 * Nat.choose (m + 2) 4 ≤
      single_page_crossings n G + n * Nat.choose (m + 1) 3) := by
  omega
