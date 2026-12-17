import AFTD.Prelude

/-!
# betweenness_centrality

Topic: graphs   Node: 769d18a3608b

Provenance: formalization of a published result. Source: arXiv:2612.25511, Section 2.1

For a simple graph G on a finite vertex type V with decidable equality and decidable adjacency, the unnormalized geodesic betweenness centrality of a vertex v is the rational number in ℚ given by half the sum over all ordered pairs of distinct vertices s, t different from v of the ratio of the number of shortest walks from s to t passing through v to the total number of shortest walks from s to t (where shortest walks are walks of length G.dist s t, and disconnected pairs contribute 0 via rational division 0 / 0 = 0).
-/

/-- Geodesic betweenness centrality of a vertex in a finite graph. -/
noncomputable def betweenness_centrality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℚ := (1 / 2 : ℚ) * ∑ s : V, ∑ t : V,
    if s ≠ v ∧ t ≠ v ∧ s ≠ t then
      (Fintype.card {p : {p : G.Walk s t // p.length = G.dist s t} // v ∈ p.1.support} : ℚ) /
      (Fintype.card {p : G.Walk s t // p.length = G.dist s t} : ℚ)
    else 0
