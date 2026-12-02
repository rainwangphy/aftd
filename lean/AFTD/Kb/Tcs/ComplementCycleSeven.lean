import AFTD.Prelude

/-!
# complement_cycle_seven

Topic: graphs   Node: 1724295671ee

Provenance: helper lemma. step towards odd_induced_subgraph_fractional_edge_cover_sharp_fourteen

The complement of the 7-cycle on the vertex set Fin 7: two distinct vertices are adjacent exactly when they are not consecutive on the cycle 0-1-2-3-4-5-6-0.
-/

/-- The complement C̄₇ of the 7-cycle on Fin 7. -/
abbrev complement_cycle_seven : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ¬ ((u.val + 1) % 7 = v.val ∨ (v.val + 1) % 7 = u.val)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, fun h' => h.2 (Or.symm h')⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩
