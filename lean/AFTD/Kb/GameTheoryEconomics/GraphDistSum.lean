import AFTD.Prelude

/-!
# graph_dist_sum

Topic: equilibria   Node: 580b6d8cca99

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.1

Given a natural number n, a simple graph G on vertices Fin n, and a vertex u : Fin n, graph_dist_sum G u is the sum over all x : Fin n of the extended distance G.edist u x, with values in ENNReal.
-/

/-- The distance sum of vertex u in graph G on Fin n. -/
noncomputable def graph_dist_sum {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ENNReal := ∑ x : Fin n, G.edist u x
