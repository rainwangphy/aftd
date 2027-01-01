import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsPlanar
import AFTD.Kb.Tcs.SimpleGraphIsMinorOfLe
import AFTD.Kb.Tcs.IsStrongOddColoring
import AFTD.Kb.Tcs.SimpleGraphIsMinor
import AFTD.Kb.Tcs.Order

/-!
# strong_odd_planar_palette

Topic: graphs   Node: 5d608e680729

Provenance: helper lemma. Submitted by @jowicoff, GH-8. Strong odd colorings of planar graphs with at most 192 colors, v1.0, 2026-12-29, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf, §1, proof of Theorem 1 conditional on Lemma 2.

Fix a finite vertex type V. Assume that in every simple planar bipartite graph on V, for every choice of part X and its complement, 48 colors suffice to make each color occur zero or oddly often on every neighborhood outside X. Then for every k, every k-colorable simple planar graph on V has a strong odd coloring with at most 48k colors.
-/

theorem strong_odd_planar_palette {V : Type*} [Fintype V]
    (incidence : ∀ (B : SimpleGraph V) [DecidableRel B.Adj], simple_graph_is_planar B →
      ∀ X : Set V, B.IsBipartiteWith X Xᶜ → ∃ f : V → Fin 48,
        ∀ y ∉ X, ∀ i : Fin 48, ((B.neighborFinset y).filter fun x => f x = i) = ∅ ∨
          Odd ((B.neighborFinset y).filter fun x => f x = i).card)
    (G : SimpleGraph V) [DecidableRel G.Adj] (pl : simple_graph_is_planar G)
    (k : ℕ) (hc : G.Colorable k) :
    ∃ f : V → Fin (48*k), is_strong_odd_coloring G f := by
  classical
  obtain ⟨c⟩ := hc
  have part (j : Fin k) : ∃ f : V → Fin 48, ∀ y : V, ∀ i : Fin 48,
      ((G.neighborFinset y).filter fun x => f x = i ∧ c x = j) = ∅ ∨
        Odd ((G.neighborFinset y).filter fun x => f x = i ∧ c x = j).card := by
    let X : Set V := {v | c v = j}
    let B := SimpleGraph.fromRel (fun v w => G.Adj v w ∧ c v = j ∧ c w ≠ j)
    have sub : B ≤ G := by
      intro v w h
      exact h.2.elim (fun t => t.1) (fun t => t.1.symm)
    have bp : simple_graph_is_planar B :=
      ⟨fun m => pl.1 (simple_graph_is_minor_of_le _ sub m),
       fun m => pl.2 (simple_graph_is_minor_of_le _ sub m)⟩
    have bi : B.IsBipartiteWith X Xᶜ := by
      refine ⟨disjoint_compl_right,?_⟩
      intro u v h
      exact h.2.elim (fun t => Or.inl t.2) (fun t => Or.inr ⟨t.2.2,t.2.1⟩)
    obtain ⟨f,hf⟩ := incidence B bp X bi
    refine ⟨f,?_⟩
    intro y i
    by_cases hy : c y = j
    · left
      apply Finset.eq_empty_of_forall_notMem
      intro x h
      obtain ⟨hx,_,e⟩ := Finset.mem_filter.mp h
      exact c.valid (G.mem_neighborFinset y x |>.mp hx) (hy.trans e.symm)
    have eq : ((G.neighborFinset y).filter fun x => f x = i ∧ c x = j) =
        (B.neighborFinset y).filter fun x => f x = i := by
      ext x
      rw [Finset.mem_filter,Finset.mem_filter,SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h,hf,hx⟩
        exact ⟨⟨h.ne,Or.inr ⟨h.symm,hx,hy⟩⟩,hf⟩
      rintro ⟨h,hf⟩
      exact ⟨sub h,hf,h.2.elim (fun t => (hy t.2.1).elim) (fun t => t.2.1)⟩
    rw [eq]
    exact hf y hy i
  choose f hf using part
  let g := fun x => finProdFinEquiv (f (c x) x,c x)
  refine ⟨g,?_,?_⟩
  · intro u v h e
    exact c.valid h (congrArg Prod.snd (finProdFinEquiv.injective e))
  intro y b
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  have eq : ((G.neighborFinset y).filter fun x => g x = finProdFinEquiv (i,j)) =
      (G.neighborFinset y).filter fun x => f j x = i ∧ c x = j := by
    ext x
    simp only [Finset.mem_filter,g,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
    by_cases h : c x = j <;> simp [h]
  rw [eq]
  exact hf j y i
