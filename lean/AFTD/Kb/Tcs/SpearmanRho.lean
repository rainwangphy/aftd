import AFTD.Prelude
import AFTD.Kb.Tcs.BetweennessCentrality
import AFTD.Kb.Tcs.PearsonCorrelation

/-!
# spearman_rho

Topic: graphs   Node: 428a9f5f2db5

Provenance: formalization of a published result. Source: arXiv:2612.25511 Def. 2.1

For a simple graph G on a finite vertex type V with decidable equality and decidable adjacency, the Spearman rank correlation coefficient between vertex degree and geodesic betweenness centrality is the Pearson correlation of the mid-rank vectors of degree and betweenness centrality.
-/

/-- Spearman rank correlation coefficient between vertex degree and betweenness centrality. -/
noncomputable def spearman_rho {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let r_deg : V → ℝ := fun v =>
    (Finset.card (Finset.filter (fun u => G.degree u < G.degree v) Finset.univ) : ℝ) +
    ((Finset.card (Finset.filter (fun u => G.degree u = G.degree v) Finset.univ) : ℝ) + 1) / 2
  let r_bet : V → ℝ := fun v =>
    (Finset.card (Finset.filter (fun u => betweenness_centrality G u < betweenness_centrality G v) Finset.univ) : ℝ) +
    ((Finset.card (Finset.filter (fun u => betweenness_centrality G u = betweenness_centrality G v) Finset.univ) : ℝ) + 1) / 2
  pearson_correlation r_deg r_bet
