import AFTD.Prelude

/-!
# multiset_order_prod_set

Topic: combinatorics   Node: 69dabd6c164a

Provenance: helper lemma. step towards op_4345_split_metacyclic_prime_subgroup_action

For a multiset B over a group G, multiset_order_prod_set B is the set π(B) of all products of the orderings of B: the Finset of g such that some permutation of a list of B has product g.
-/

/-- The set of products of all orderings of a multiset over a group. -/
noncomputable def multiset_order_prod_set {G : Type*} [Group G] [DecidableEq G] (B : Multiset G) : Finset G := (B.toList.permutations.map List.prod).toFinset
