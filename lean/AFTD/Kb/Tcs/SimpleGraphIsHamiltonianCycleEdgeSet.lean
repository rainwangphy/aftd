import AFTD.Prelude

/-!
# simple_graph_is_hamiltonian_cycle_edge_set

Topic: graphs   Node: 33c3b0e13e77

Provenance: formalization of a published result. Source: arXiv:2612.25268, Section 1, definitions preceding Proposition 3. Cycles are counted by their undirected edge sets, independent of starting point and direction.

For a simple graph G on a type with decidable equality, simple_graph_is_hamiltonian_cycle_edge_set G S means that S is a set of unordered vertex pairs equal to the edge set of some closed walk in G which is a Hamilton cycle.
-/

def simple_graph_is_hamiltonian_cycle_edge_set {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Set (Sym2 V)) : Prop :=
  ∃ x, ∃ p : G.Walk x x, p.IsHamiltonianCycle ∧ S = p.edgeSet
