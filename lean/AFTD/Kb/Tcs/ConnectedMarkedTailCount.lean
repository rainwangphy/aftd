import AFTD.Prelude

/-!
# connected_marked_tail_count

Topic: graphs   Node: 97c1c61e61d6

Provenance: formalization of a published result. Source: arXiv:2612.00029

For an arbitrary finite type V, a simple graph H on V, a finset S of vertices, and a natural number k, connected_marked_tail_count H S k is the number of finsets X of V containing S with cardinality at least k such that the induced subgraph of H on X is connected.
-/

/-- The number of vertex subsets containing S of size at least k inducing a connected subgraph. -/
noncomputable def connected_marked_tail_count {V : Type*} [Fintype V]
    (H : SimpleGraph V) (S : Finset V) (k : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter
    (fun X => S ⊆ X ∧ k ≤ X.card ∧ (H.induce (X : Set V)).Connected)).card
