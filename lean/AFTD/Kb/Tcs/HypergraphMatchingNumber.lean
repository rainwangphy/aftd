import AFTD.Prelude

/-!
# hypergraph_matching_number

Topic: combinatorics   Node: 0fac160ea2fe

Provenance: formalization of a published result. Source: arXiv:2612.30945, Section 1, line 119

The matching number ν(H) of a hypergraph H is the maximum cardinality of a set of pairwise disjoint edges in H.
-/

/-- The matching number ν(H) of a hypergraph H is the maximum size of a matching (set of pairwise disjoint edges) in H. -/
def hypergraph_matching_number {V : Type*} [DecidableEq V] (H : Finset (Finset V)) : ℕ := (H.powerset.filter fun M => ∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → Disjoint e1 e2).sup Finset.card
