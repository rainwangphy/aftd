import AFTD.Prelude

/-!
# complete_graph_coloring_equiv

Topic: graphs   Node: 996095e17e8a

Provenance: helper lemma. folklore

For every natural number r, every proper r-coloring of the complete graph on Fin r is a permutation of Fin r.
-/

/-- Every proper r-coloring of the complete graph K_r is a permutation of its vertices. -/
theorem complete_graph_coloring_equiv (r : ℕ)
    (f : (SimpleGraph.completeGraph (Fin r)).Coloring (Fin r)) :
    ∃ π : Equiv.Perm (Fin r), ∀ x, f x = π x := by
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hneq
    have hadj : (SimpleGraph.completeGraph (Fin r)).Adj x y := by
      rw [SimpleGraph.top_adj]
      exact hneq
    have hadj' := f.map_adj hadj
    rw [SimpleGraph.top_adj] at hadj'
    exact hadj' hxy
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  refine ⟨Equiv.ofBijective f hbij, ?_⟩
  intro x
  exact (Equiv.ofBijective_apply f hbij x).symm
