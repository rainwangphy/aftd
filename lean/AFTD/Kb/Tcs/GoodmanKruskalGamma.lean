import AFTD.Prelude
import AFTD.Kb.Tcs.ConcordantPairs
import AFTD.Kb.Tcs.DiscordantPairs

/-!
# goodman_kruskal_gamma

Topic: graphs   Node: ee40cad1c2ea

Provenance: formalization of a published result. Source: arXiv:2612.25511, Definition 2.1

For a simple graph G on a finite vertex type V with decidable equality and decidable adjacency, the Goodman-Kruskal rank correlation gamma between vertex degree and betweenness centrality is the rational number ((concordant_pairs G : ℚ) - (discordant_pairs G : ℚ)) / ((concordant_pairs G : ℚ) + (discordant_pairs G : ℚ)).
-/

/-- The Goodman-Kruskal rank correlation gamma between degree and betweenness centrality. -/
noncomputable def goodman_kruskal_gamma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℚ := ((concordant_pairs G : ℚ) - (discordant_pairs G : ℚ)) /
  ((concordant_pairs G : ℚ) + (discordant_pairs G : ℚ))
