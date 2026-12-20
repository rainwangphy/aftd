import AFTD.Prelude

/-!
# sum_ncg_induced_graph

Topic: equilibria   Node: afdd610ed1fa

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.1

Given a natural number n and a strategy profile S : Fin n → Finset (Fin n) in the sum network creation game, the induced simple graph on vertex type Fin n where distinct vertices u and v are adjacent if and only if v ∈ S u or u ∈ S v.
-/

/-- The simple undirected graph on Fin n induced by a strategy profile S in the sum network creation game. -/
def sum_ncg_induced_graph {n : ℕ} (S : Fin n → Finset (Fin n)) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun u v => v ∈ S u
