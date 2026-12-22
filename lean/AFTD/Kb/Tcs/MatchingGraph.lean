import AFTD.Prelude

/-!
# matching_graph

Topic: combinatorics   Node: 2c4aa8d18f2a

Provenance: formalization of a published result. Source: arXiv:2612.29928, Section 1

For a natural number m, matching_graph m is the simple graph consisting of m disjoint edges, with vertex set Fin m × Fin 2 where (i, a) is adjacent to (j, b) if and only if i = j and a ≠ b.
-/

/-- Matching graph mK_2 on Fin m × Fin 2 consisting of m disjoint edges. -/
def matching_graph (m : ℕ) : SimpleGraph (Fin m × Fin 2) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩
