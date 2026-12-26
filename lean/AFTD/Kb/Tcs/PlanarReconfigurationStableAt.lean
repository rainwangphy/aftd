import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPlanar
import AFTD.Kb.Tcs.SimpleGraphReconfigurationGraph
import AFTD.Kb.Tcs.GraphMatchingNum

/-!
# planar_reconfiguration_stable_at

Topic: graphs   Node: 5f65dbcff4d2

Provenance: formalization of a published result. Source: arXiv:2612.41364 Sec. 6, paragraph 2

A natural number K is a stability threshold bound for the class of finite simple planar graphs of maximum degree at most Δ if every finite simple planar graph G of maximum degree at most Δ satisfies diam(R_k(G)) = |V(G)| + μ(G) for all k ≥ K.
-/

/-- A natural number K is a stability threshold bound for finite simple planar graphs of maximum degree at most Δ. -/
def planar_reconfiguration_stable_at (Δ : ℕ) (K : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    simple_graph_is_planar G → G.maxDegree ≤ Δ → ∀ k : ℕ, K ≤ k →
    (simple_graph_reconfiguration_graph G k).ediam = (Fintype.card V : ℕ∞) + graph_matching_num G
