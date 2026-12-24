import AFTD.Prelude
import AFTD.Kb.Tcs.TokenSlideStep

/-!
# token_sliding_config_graph

Topic: graphs   Node: 349785c89571

Provenance: formalization of a published result. Source: arXiv:2612.35252, Section 1.3

The configuration graph of independent sets of size k of a simple graph G under token sliding has as vertices the k-element independent sets of G, with an edge between two independent sets if one is obtained from the other by a single token-slide step.
-/

/-- The configuration graph of independent sets of size k of a simple graph G under token sliding. -/
def token_sliding_config_graph {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph {s : Finset V // s.card = k ∧ G.IsIndepSet (s : Set V)} := SimpleGraph.fromRel (fun s₁ s₂ => token_slide_step G s₁.1 s₂.1)
