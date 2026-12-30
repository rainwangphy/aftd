import AFTD.Prelude

/-!
# is_witness_system

Topic: graphs   Node: cdec60758a8a

Provenance: formalization of a published result. Source: arXiv:2612.46373, Definition 2.1

A family of subsets W_v ⊆ N_G(v) for each vertex v of G is a witness system of G with parameter r if |W_v| = min(d_G(v), r) for all v in V(G).
-/

/-- A witness system with parameter r is a family of subsets W_v ⊆ N(v) with |W_v| = min(d(v), r). -/
def is_witness_system {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (W : V → Finset V) : Prop := (∀ v : V, W v ⊆ G.neighborFinset v) ∧ (∀ v : V, (W v).card = min (G.degree v) r)
