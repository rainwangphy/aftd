import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphNonbacktrackingSubsetHittingTime

/-!
# simple_graph_nonbacktracking_hitting_time

Topic: graphs   Node: 2b3282f4703f

Provenance: formalization of a published result. Source: arXiv:2612.12817 Section 2.1

For a finite simple graph G on vertex type V with decidable adjacency and darts e, f of G, simple_graph_nonbacktracking_hitting_time G e f is simple_graph_nonbacktracking_subset_hitting_time G {f} e.
-/

/-- First hitting time between single darts in the nonbacktracking random walk. -/
noncomputable def simple_graph_nonbacktracking_hitting_time {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (e f : G.Dart) : ℝ := simple_graph_nonbacktracking_subset_hitting_time G {f} e
