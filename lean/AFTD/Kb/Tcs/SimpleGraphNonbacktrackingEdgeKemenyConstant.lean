import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingHittingTime

/-!
# simple_graph_nonbacktracking_edge_kemeny_constant

Topic: graphs   Node: b9e0f3a30846

Provenance: formalization of a published result. Source: arXiv:2612.12817 Eq. (2.4). The Lean writes the number 2m of directed edges as Fintype.card G.Dart.

The directed-edge nonbacktracking Kemeny constant. With V : Type* implicit and [Fintype V], it takes a simple graph G on V with [DecidableRel G.Adj] and returns the real number (1 / (Fintype.card G.Dart : ℝ) ^ 2) * ∑ e : G.Dart, ∑ f : G.Dart, simple_graph_nonbacktracking_hitting_time G e f: the sum over all ordered pairs (e, f) of darts of G of the nonbacktracking hitting time from the dart e to the dart f (knowledge-base definition simple_graph_nonbacktracking_hitting_time G e f, start e first, target f second), divided by the square of the number of darts of G. The number of darts Fintype.card G.Dart is twice the number of edges, 2m.
-/

noncomputable def simple_graph_nonbacktracking_edge_kemeny_constant {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := (1 / (Fintype.card G.Dart : ℝ) ^ 2) * ∑ e : G.Dart, ∑ f : G.Dart, simple_graph_nonbacktracking_hitting_time G e f
