import AFTD.Prelude
import AFTD.Kb.Tcs.GrunbaumCounterexampleVertexSet

/-!
# min_grunbaum_counterexample_order

Topic: graphs   Node: 7bfe2cbd0972

Provenance: formalization of a published result. Source: arXiv:2612.12823 Sec. 5

The minimum number of vertices of a counterexample to Grünbaum's conjecture, defined as sInf grunbaum_counterexample_vertex_set.
-/

/-- Minimum number of vertices of a counterexample to Grünbaum's conjecture. -/
noncomputable def min_grunbaum_counterexample_order : ℕ := sInf grunbaum_counterexample_vertex_set
