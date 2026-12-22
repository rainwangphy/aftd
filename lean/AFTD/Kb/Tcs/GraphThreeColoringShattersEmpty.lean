import AFTD.Prelude

/-!
# graph_three_coloring_shatters_empty

Topic: graphs   Node: 9fc59834fef1

Provenance: helper lemma. arXiv:2612.30951 Sec. 2.1

If a simple graph G admits a proper 3-coloring, then the empty set of vertices is shattered by the proper 3-colorings of G.
-/

/-- The empty set of vertices is always shattered by proper 3-colorings in any 3-colorable graph. -/
theorem graph_three_coloring_shatters_empty {V : Type*} (G : SimpleGraph V)
    (c : G.Coloring (Fin 3)) :
    ∀ ρ : (∅ : Finset V) → Fin 3, ∃ c' : G.Coloring (Fin 3), ∀ x : (∅ : Finset V), c' x = ρ x := by
  intro ρ
  refine ⟨c, ?_⟩
  intro x
  exact absurd x.2 (Finset.notMem_empty x.1)
