import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedWeightedDist

/-!
# weighted_neighborhood

Topic: graphs   Node: 94ac3b6c87b5

Provenance: formalization of a published result. Source: arXiv:2612.02839, Definition 2.4

For a simple graph G on vertex type V with positive integer vertex weights w : V → ℕ+, the weighted k-neighborhood of a vertex v is the set of all vertices u : V whose directed weighted distance from v is at most k.
-/

/-- The weighted k-neighborhood of a vertex v in a vertex-weighted simple graph. -/
def weighted_neighborhood {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) (v : V) (k : ℕ) : Set V := {u : V | directed_weighted_dist G w v u ≤ (k : ℕ∞)}
