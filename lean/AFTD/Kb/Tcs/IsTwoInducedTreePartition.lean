import AFTD.Prelude

/-!
# is_two_induced_tree_partition

Topic: graphs   Node: 0ae42fb1ccd3

Provenance: formalization of a published result. Source: arXiv:2612.24884

A subset S partitions V(H) into two induced trees separating u from v if u is in S, v is outside S, and both S and its complement induce trees in H.
-/

/-- Predicate for a bipartition of V(H) separating u from v where both induced subgraphs are trees. -/
def is_two_induced_tree_partition {V : Type*} (H : SimpleGraph V) (u v : V) (S : Set V) : Prop := u ∈ S ∧ v ∉ S ∧ (H.induce S).IsTree ∧ (H.induce (Sᶜ)).IsTree
