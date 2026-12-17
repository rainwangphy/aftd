import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphCone
import AFTD.Kb.Tcs.SimpleGraphRamseyNumber

/-!
# f_conn

Topic: combinatorics   Node: 123137f0e74a

Provenance: formalization of a published result. Source: arXiv:2612.21986 Section 1 and Section 5

For each integer n ≥ 1, f_conn(n) is the supremum of the ratio r(H⁺)/r(H) of two-colour Ramsey numbers over all connected simple graphs H on n vertices, where H⁺ is the cone over H obtained by adding an apex vertex adjacent to all vertices of H.
-/

/-- Maximum ratio r(H⁺)/r(H) of two-colour Ramsey numbers over all connected graphs H on n vertices. -/
noncomputable def f_conn (n : ℕ) : ℝ := sSup { r : ℝ | ∃ (H : SimpleGraph (Fin n)), H.Connected ∧ r = (simple_graph_ramsey_number (simple_graph_cone H) (simple_graph_cone H) : ℝ) / (simple_graph_ramsey_number H H : ℝ) }
