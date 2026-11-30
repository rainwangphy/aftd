import AFTD.Prelude

/-!
# is_valid_temporal_cut

Topic: distributed   Node: 2a3a79c3912d

Provenance: formalization of a published result. Source: arXiv:2611.37489 Section 5

For a vertex type V, T : ℕ, vertices s, v : V, and a subset U of V × Fin (T + 1), is_valid_temporal_cut T s v U asserts that (s, 0) is in U, (v, Fin.last T) is not in U, and for all u : V and t : Fin T, if (u, t.castSucc) is in U then (u, t.succ) is in U.
-/

/-- A valid temporal cut separating (s, 0) from (v, T) with no storage arc leaving U. -/
def is_valid_temporal_cut {V : Type*} (T : ℕ)
    (s v : V) (U : Set (V × Fin (T + 1))) : Prop := (s, 0) ∈ U ∧ (v, Fin.last T) ∉ U ∧
  ∀ (u : V) (t : Fin T), (u, t.castSucc) ∈ U → (u, t.succ) ∈ U
