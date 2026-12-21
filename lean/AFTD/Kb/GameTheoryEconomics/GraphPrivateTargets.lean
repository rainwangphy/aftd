import AFTD.Prelude

/-!
# graph_private_targets

Topic: equilibria   Node: e5bfe01f949d

Provenance: formalization of a published result. Source: arXiv:2612.27395 Definition 2.1 and Section 2.2, Exact Computation, using the unique first-step criterion

For implicit natural n, simple graph G on Fin n, natural L and u,v : Fin n, graph_private_targets G L u v is the Set (Fin n) of all x with G.edist u x = L, G.Adj u v and G.edist v x + 1 = L, such that every w adjacent to u with G.edist w x + 1 = L equals v. Distances and the additions by one are in ENat. Thus v is the unique possible first step to x at distance L.
-/

def graph_private_targets {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (u v : Fin n) : Set (Fin n) := {x | G.edist u x = (L : ENat) ∧ G.Adj u v ∧ G.edist v x + 1 = (L : ENat) ∧
    ∀ w, G.Adj u w → G.edist w x + 1 = (L : ENat) → w = v}
