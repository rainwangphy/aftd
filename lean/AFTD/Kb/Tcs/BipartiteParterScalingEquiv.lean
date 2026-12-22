import AFTD.Prelude

/-!
# bipartite_parter_scaling_equiv

Topic: graphs   Node: c29db7c9ff6a

Provenance: formalization of a published result. Source: arXiv:2612.24884

Two square real matrices A₁ and A₂ indexed by Fin n ⊕ Fin n are bipartite Parter scaling equivalent if their off-diagonal entries agree (A₁ u v = A₂ u v for all u ≠ v) and their diagonal entries differ by scaling on the left part by a nonzero real t and on the right part by 1/t: there exists t ≠ 0 such that A₂ (Sum.inl i) (Sum.inl i) = t * A₁ (Sum.inl i) (Sum.inl i) for all i : Fin n, and A₂ (Sum.inr j) (Sum.inr j) = (1 / t) * A₁ (Sum.inr j) (Sum.inr j) for all j : Fin n.
-/

/-- Two matrices are scaling equivalent if their off-diagonals agree and diagonals differ by scaling L by t and R by 1/t. -/
def bipartite_parter_scaling_equiv {n : ℕ}
    (A₁ A₂ : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop := (∀ u v, u ≠ v → A₁ u v = A₂ u v) ∧
  ∃ t : ℝ, t ≠ 0 ∧
    (∀ i : Fin n, A₂ (Sum.inl i) (Sum.inl i) = t * A₁ (Sum.inl i) (Sum.inl i)) ∧
    (∀ j : Fin n, A₂ (Sum.inr j) (Sum.inr j) = (1 / t) * A₁ (Sum.inr j) (Sum.inr j))
