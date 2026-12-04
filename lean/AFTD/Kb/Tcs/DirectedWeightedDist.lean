import AFTD.Prelude

/-!
# directed_weighted_dist

Topic: graphs   Node: 46533b43435d

Provenance: formalization of a published result. Source: arXiv:2612.02839 Definition 2.2

For a simple graph G on vertex type V and vertex weights w : V → ℕ+, the directed weighted distance directed_weighted_dist G w u v in ℕ∞ from vertex u to vertex v is the infimum over all walks p in G from u to v of the sum of weights (w x : ℕ) over all vertices x in p.support.dropLast (the vertices of p excluding the destination v).
-/

/-- The directed weighted distance from u to v in G with vertex weights w. -/
noncomputable def directed_weighted_dist {V : Type*} (G : SimpleGraph V) (w : V → ℕ+) (u v : V) : ℕ∞ := ⨅ p : G.Walk u v, (((p.support.dropLast.map (fun x => (w x : ℕ))).sum : ℕ) : ℕ∞)
