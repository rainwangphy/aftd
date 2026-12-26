import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph
import AFTD.Kb.Tcs.GraphMatchingNum

/-!
# bipartite_reconfiguration_stable_at

Topic: graphs   Node: d795db7cce41

Provenance: formalization of a published result. Source: arXiv:2612.41364, Section 1

A natural number K is a stability threshold bound for the class of finite simple bipartite graphs of maximum degree at most Δ if every finite simple bipartite graph G of maximum degree at most Δ satisfies diam(R_k(G)) = |V(G)| + μ(G) for all k ≥ K.
-/

/-- A natural number K is a stability threshold bound for the class of finite simple bipartite graphs of maximum degree at most Δ if for every such graph G and every k ≥ K, the extended diameter of the k-colouring reconfiguration graph equals |V(G)| + μ(G). -/
def bipartite_reconfiguration_stable_at (Δ : ℕ) (K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsBipartite → G.maxDegree ≤ Δ → ∀ k : ℕ, K ≤ k →
    (simple_graph_reconfiguration_graph G k).ediam = (Fintype.card V : ℕ∞) + graph_matching_num G
