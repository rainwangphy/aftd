import AFTD.Prelude

/-!
# fixed_core_leaf_span

Topic: graphs   Node: f08bd86d44e1

Provenance: formalization of a published result. Source: Fangyuan Lin, What random subtree lengths reveal about trees, §§2 and 4, Theorem 4.2 and Conjecture 4.4, https://arxiv.org/html/2612.02091v1. Evans and Lanoue, Recovering a tree from the lengths of subtrees spanned by a randomly chosen sequence of leaves.

For implicit natural v and m, let K be any simple graph on Fin v, let a : Fin m → Fin v give each labelled leaf's attachment, let p be a permutation of Fin m, and let j be natural. Return zero outside 2≤j≤m. In that range form the natural infimum of the cardinalities of vertex finsets S of Fin v whose induced graph in K is Connected and which contain a(p(i)) for every i : Fin m with i.val<j. Return j plus (that infimum minus one, with natural subtraction). This total definition computes the spanned edge length for the unit trees in the conjecture.
-/

noncomputable def fixed_core_leaf_span {v m : ℕ} (K : SimpleGraph (Fin v))
    (a : Fin m → Fin v) (p : Equiv.Perm (Fin m)) (j : ℕ) : ℕ := if 2 ≤ j ∧ j ≤ m then j + (sInf {b : ℕ | ∃ S : Finset (Fin v),
    S.card = b ∧ (K.induce (S : Set (Fin v))).Connected ∧
    ∀ i : Fin m, i.val < j → a (p i) ∈ S} - 1) else 0
