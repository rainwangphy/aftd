import AFTD.Prelude

/-!
# preorder_has_perfect_matching

Topic: combinatorics   Node: ee5fc6dc367b

Provenance: formalization of a published result. Source: arXiv:2611.35499 Section 1 and Definition 5.1

For a preorder τ on [n] and subsets S, T ⊆ [n], the induced bipartite subgraph G_τ[S, T] has a perfect matching if there exists a bijection e : S ≃ T such that s ⪯ e(s) for all s ∈ S.
-/

/-- A bipartite subgraph G_τ[S, T] induced by disjoint vertex subsets has a perfect matching if there is an order-preserving bijection between them. -/
def preorder_has_perfect_matching {n : ℕ} [Preorder (Fin n)] (S T : Finset (Fin n)) : Prop := ∃ e : S ≃ T, ∀ s : S, (s : Fin n) ≤ (e s : Fin n)
