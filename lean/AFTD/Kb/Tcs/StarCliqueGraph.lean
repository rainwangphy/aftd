import AFTD.Prelude

/-!
# star_clique_graph

Topic: graphs   Node: 61b4b09dab6d

Provenance: formalization of a published result. Source: arXiv:2612.13221 Lemma 2.3

For natural numbers n, p, and q, star_clique_graph n p q is the simple graph on the disjoint union of a clique K_n on Fin n and a star K_{1, q - p} with center c (Sum.inr none) and q - p leaves (Sum.inr (some j)), with 2*p edges connecting the star center to the first 2*p vertices of the clique.
-/

/-- The star-clique graph on K_n and K_{1, q-p} with 2p edges between the center and the clique. -/
def star_clique_graph (n p q : ℕ) : SimpleGraph (Sum (Fin n) (Option (Fin (q - p)))) := {
  Adj := fun u v =>
    (∃ i j : Fin n, u = Sum.inl i ∧ v = Sum.inl j ∧ i ≠ j) ∨
    (∃ (i : Fin n), (u = Sum.inl i ∧ v = Sum.inr none ∧ i.val < 2 * p) ∨
                    (u = Sum.inr none ∧ v = Sum.inl i ∧ i.val < 2 * p)) ∨
    (∃ (j : Fin (q - p)), (u = Sum.inr none ∧ v = Sum.inr (some j)) ∨
                          (u = Sum.inr (some j) ∧ v = Sum.inr none))
}
