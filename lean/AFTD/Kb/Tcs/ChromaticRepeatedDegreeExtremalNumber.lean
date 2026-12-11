import AFTD.Prelude
import AFTD.Kb.Tcs.RepeatedDegreeEdgeCount

/-!
# chromatic_repeated_degree_extremal_number

Topic: graphs   Node: 1a315b0e1b97

Provenance: formalization of a published result. Source: arXiv:2612.16388, Section 1, definition of AT_r(n, s)

For natural numbers r and n, and a real number s, chromatic_repeated_degree_extremal_number r n s is the maximum number of edges in an r-colorable simple graph on Fin n whose endpoints of equal degree form at most s edges, or 0 if no such graph exists.
-/

/-- Extremal number of edges in an r-colorable graph on Fin n with at most s repeated-degree edges. -/
noncomputable def chromatic_repeated_degree_extremal_number (r n : ℕ) (s : ℝ) : ℕ := open scoped Classical in
  Finset.sup
    (Finset.univ.filter fun G : SimpleGraph (Fin n) =>
      G.Colorable r ∧ (repeated_degree_edge_count G : ℝ) ≤ s)
    (fun G => G.edgeFinset.card)
