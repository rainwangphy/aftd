import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteReversedEdges

/-!
# bipartite_reversed_edge_systems

Topic: combinatorics   Node: 27079ddcaa82

Provenance: formalization of a published result. Source: arXiv:2612.49318, Section 3

Given a finite type V with decidable equality, a simple graph G on V with decidable adjacency, and two subsets A, B : Set V, bipartite_reversed_edge_systems G A B is the Finset (Finset (Sym2 V)) of subsets S in G.edgeFinset.powerset such that there exists a linear order L on V with S = bipartite_reversed_edges G A B L.
-/

/-- The Finset of all subsets of G.edgeFinset that are the reversed edges of some linear order on V. -/
noncomputable def bipartite_reversed_edge_systems
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Set V) : Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter (fun S => ∃ L : LinearOrder V, S = bipartite_reversed_edges G A B L)
