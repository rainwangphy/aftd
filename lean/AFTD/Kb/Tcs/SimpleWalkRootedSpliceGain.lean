import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_rooted_splice_gain

Topic: graphs   Node: d3c734466df9

Provenance: original. Related work: Signed difference in AFTD's simple_walk_pendant_splice_index_decomposition, motivated by Palacios et al., arXiv:2611.34295, section 3.

For any finite vertex type V, simple graph G on V, root r in V and natural lengths a,b (including zero), return the rational difference between two values of simple_walk_hitting_time_index: first the index after attaching a single pendant path on a+b new vertices at r, minus the index after attaching a path on b new vertices at r and then a path on a new vertices at the copy of r in that attachment. Use tree_attach_pendant_path for each attachment. The definition has no connectivity hypothesis.
-/

noncomputable def simple_walk_rooted_splice_gain {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) (a b : ℕ) : ℚ := simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) G r) - simple_walk_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (Sum.inr r))
