import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_hitting_time_index

Topic: graphs   Node: 79ed2dcfe86e

Provenance: formalization of a published result. Source: Palacios, Tamura, Wiberg and Petojević, The hitting time index: bounds, a sharp threshold, the proof of a conjecture and the disproof of another conjecture, §§1 and 3 after Table 1, https://arxiv.org/html/2611.34295v1.

For every type V with Fintype V and an input G : SimpleGraph V, return a rational number. Sum over all ordered pairs u,v of vertices in V the maximum of the two rational values simple_walk_mean_hit G u v and simple_walk_mean_hit G v u, and divide this rational sum by two. The hitting times are obtained from the given graph by the KB definition simple_walk_mean_hit. On connected graphs this sums the larger directed hitting time over unordered distinct pairs.
-/

noncomputable def simple_walk_hitting_time_index {V : Type*} [Fintype V]
    (G : SimpleGraph V) : ℚ := (∑ u : V, ∑ v : V, max (simple_walk_mean_hit G u v) (simple_walk_mean_hit G v u)) / 2
