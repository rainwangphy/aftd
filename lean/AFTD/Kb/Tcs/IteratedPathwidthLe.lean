import AFTD.Prelude

/-!
# iterated_pathwidth_le

Topic: graphs   Node: 861f2af6eb98

Provenance: formalization of a published result. Source: arXiv:2612.04784 Section 1.1

For a simple graph G on V, k : ℕ and a finite vertex set S : Finset V, iterated_pathwidth_le G k S asserts that the iterated pathwidth of the induced subgraph G[S] is at most k: for k = 0, S is a clique of G and |S| = 0; for k + 1, either S is a clique of G with |S| ≤ k + 1, or there exists a path decomposition (bag_t : Fin N → Finset V) of G[S] such that every bag satisfies iterated_pathwidth_le G k (bag_t).
-/

/-- The predicate iterated_pathwidth_le G k S asserts that IPW(G[S]) ≤ k. -/
def iterated_pathwidth_le {V : Type*} (G : SimpleGraph V) : ℕ → Finset V → Prop
  | 0, S => (S : Set V).Pairwise G.Adj ∧ S.card = 0
  | k + 1, S =>
      ((S : Set V).Pairwise G.Adj ∧ S.card ≤ k + 1) ∨
      ∃ (N : ℕ) (bag : Fin N → Finset V),
        (∀ t, bag t ⊆ S) ∧
        (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∃ t, u ∈ bag t ∧ v ∈ bag t) ∧
        (∀ v ∈ S, ∃ t, v ∈ bag t) ∧
        (∀ v ∈ S, ∀ i j k : Fin N, i ≤ j → j ≤ k → v ∈ bag i → v ∈ bag k → v ∈ bag j) ∧
        ∀ t, iterated_pathwidth_le G k (bag t)
