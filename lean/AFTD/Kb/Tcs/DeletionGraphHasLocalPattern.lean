import AFTD.Prelude

/-!
# deletion_graph_has_local_pattern

Topic: combinatorics   Node: 3d83f1ec937e

Provenance: formalization of a published result. Source: arXiv:2612.04750 (Edge Deletion in Multicolor Ramsey Problems for Stars and Complete Graphs), Section 2 and Theorem 2.3: the odd-h mixed condition 'some U ⊆ V(F) with |U| = a such that F[U] has no isolates and |E(F[U])| ≥ f_0'.

Local criterion for a deletion graph. With the vertex type V implicit, the definition takes, in this order, F : SimpleGraph V and natural numbers a and f₀, and returns a Prop: there exists a finite set U : Finset V with U.card = a such that (1) every u ∈ U has a neighbour w ∈ U in F (the induced subgraph F[U] has no isolated vertex), and (2) the set of edges e ∈ F.edgeSet both of whose endpoints lie in U (every v ∈ e is in U) has extended cardinality (Set.encard) at least f₀.
-/

def deletion_graph_has_local_pattern {V : Type*} (F : SimpleGraph V) (a f₀ : ℕ) : Prop :=
  ∃ U : Finset V, U.card = a ∧ (∀ u ∈ U, ∃ w ∈ U, F.Adj u w) ∧
    (f₀ : ℕ∞) ≤ Set.encard {e : Sym2 V | e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ U}
