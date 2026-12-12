import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphVertexNonbacktrackingHittingMatrix

/-!
# simple_graph_nonbacktracking_vertex_hitting_kemeny_constant

Topic: graphs   Node: 41ff2d0f0bf3

Provenance: formalization of a published result. Source: arXiv:2612.12817 Eq. (2.5). The Lean writes 2m as Fintype.card G.Dart.

The vertex first-hitting-time nonbacktracking Kemeny constant. With V : Type* implicit and [Fintype V], it takes a simple graph G on V with [DecidableRel G.Adj] and returns the real number ∑ u : V, ∑ v : V, ((G.degree u : ℝ) / (Fintype.card G.Dart : ℝ)) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v * ((G.degree v : ℝ) / (Fintype.card G.Dart : ℝ)): the sum over all ordered pairs (u, v) of vertices of π_u · M(u, v) · π_v, where π_x is the degree of x divided by the number of darts of G (Fintype.card G.Dart, twice the number of edges) and M(u, v) is the knowledge-base definition simple_graph_vertex_nonbacktracking_hitting_matrix G u v.
-/

noncomputable def simple_graph_nonbacktracking_vertex_hitting_kemeny_constant {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := ∑ u : V, ∑ v : V, ((G.degree u : ℝ) / (Fintype.card G.Dart : ℝ)) * simple_graph_vertex_nonbacktracking_hitting_matrix G u v * ((G.degree v : ℝ) / (Fintype.card G.Dart : ℝ))
