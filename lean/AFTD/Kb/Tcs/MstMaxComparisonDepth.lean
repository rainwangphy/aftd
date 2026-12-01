import AFTD.Prelude
import AFTD.Kb.Tcs.MstOptimalComparisonDepth

/-!
# mst_max_comparison_depth

Topic: algorithms   Node: 11b00f77f072

Provenance: formalization of a published result. Source: arXiv:2611.40522, Section 1 (Model and Results), Corollary 4 and Theorem 5. OP-2680.

At a positive edge count, take the supremum in the natural numbers of optimal comparison depths over all connected finite simple graphs with that many labelled edges. At zero use zero.
-/

noncomputable def mst_max_comparison_depth (m : ℕ) : ℕ := if m = 0 then 0 else sSup {d : ℕ | ∃ (n : ℕ) (G : SimpleGraph (Fin n))
    (edges : Fin m ≃ G.edgeSet), G.Connected ∧ mst_optimal_comparison_depth G edges = d}
