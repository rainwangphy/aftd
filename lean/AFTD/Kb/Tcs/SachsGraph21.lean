import AFTD.Prelude

/-!
# sachs_graph_21

Topic: combinatorics   Node: 515e3636d9ac

Provenance: formalization of a published result. Source: arXiv:2612.06228 Section 1; H. Sachs (1962)

The Sachs graph of order 21 on vertex set Fin 21, where two distinct vertices u, v < 20 are adjacent if (u.val + 1 + v.val + 1) ≡ 0 or 1 mod 4, and vertex 20 is adjacent to v < 20 if v.val + 1 is even.
-/

/-- The 21-vertex self-complementary Sachs graph on vertex set Fin 21. -/
def sachs_graph_21 : SimpleGraph (Fin 21) where
  Adj u v := u ≠ v ∧
    ((u.val < 20 ∧ v.val < 20 ∧ ((u.val + 1 + (v.val + 1)) % 4 = 0 ∨ (u.val + 1 + (v.val + 1)) % 4 = 1)) ∨
     (u.val = 20 ∧ v.val < 20 ∧ (v.val + 1) % 2 = 0) ∨
     (v.val = 20 ∧ u.val < 20 ∧ (u.val + 1) % 2 = 0))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv, h4⟩ | ⟨hu, hv, h2⟩ | ⟨hu, hv, h2⟩
    · rw [add_comm (u.val + 1)] at h4
      exact Or.inl ⟨hv, hu, h4⟩
    · exact Or.inr (Or.inr ⟨hu, hv, h2⟩)
    · exact Or.inr (Or.inl ⟨hu, hv, h2⟩)⟩
  loopless := ⟨by intro u ⟨hne, _⟩; exact hne rfl⟩
