import AFTD.Prelude
import AFTD.Kb.Tcs.BetweennessCentrality

/-!
# discordant_pairs

Topic: graphs   Node: 2f2b9bc64746

Provenance: formalization of a published result. Source: arXiv:2612.25511, Section 2.1

For a simple graph G on a finite vertex type V with decidable equality and decidable adjacency, the number of discordant pairs between vertex degree and betweenness centrality is the cardinality of the set of 2-element subsets {u, v} of V such that ((G.degree u : ℚ) - (G.degree v : ℚ)) * (betweenness_centrality G u - betweenness_centrality G v) < 0.
-/

/-- The number of discordant pairs between vertex degree and geodesic betweenness centrality. -/
noncomputable def discordant_pairs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ := ((Finset.univ : Finset V).powersetCard 2).filter (fun pair =>
    ∃ u v : V, pair = {u, v} ∧
      ((G.degree u : ℚ) - (G.degree v : ℚ)) *
        (betweenness_centrality G u - betweenness_centrality G v) < 0
  ) |>.card
