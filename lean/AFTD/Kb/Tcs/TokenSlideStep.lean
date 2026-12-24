import AFTD.Prelude

/-!
# token_slide_step

Topic: graphs   Node: db7216efa2f7

Provenance: formalization of a published result. Source: arXiv:2612.35252 Sec. 2

Two finite independent sets I and J (as Finset V) in a simple graph G on a type V with decidable equality satisfy token_slide_step G I J if both are independent sets in G and there exist vertices u, v : V such that u ∈ I, v ∉ I, G.Adj u v, and J = insert v (I.erase u).
-/

/-- Single-step token slide between finite independent sets in a graph. -/
def token_slide_step {V : Type*} [DecidableEq V] (G : SimpleGraph V) (I J : Finset V) : Prop := G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
    ∃ u v : V, u ∈ I ∧ v ∉ I ∧ G.Adj u v ∧ J = insert v (I.erase u)
