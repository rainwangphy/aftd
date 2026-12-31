import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedTree
import AFTD.Kb.Tcs.TreeCutCost

/-!
# tree_min_cut

Topic: algorithms   Node: 61d3df3b58fa

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:379

Given a finite type V with decidable equality, a capacitated tree T : CapacitatedTree V, and a subset S : Finset V, tree_min_cut T S is the minimum over all colorings x : T.VT → Bool extending the membership bits of S on the leaves of tree_cut_cost T x.
-/

/-- The minimum tree cut cost separating S from its complement. -/
noncomputable def tree_min_cut {V : Type*} [Fintype V] [DecidableEq V]
    (T : CapacitatedTree V) (S : Finset V) : ℚ :=
  haveI := T.fintypeVT
  haveI := T.decEqVT
  let valid := Finset.univ.filter fun (x : T.VT → Bool) => ∀ v : V, x (T.leaf v) = decide (v ∈ S)
  have hne : valid.Nonempty := ⟨fun u =>
    if h : ∃ v : V, T.leaf v = u then decide (Classical.choose h ∈ S) else false, by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun v => ?_⟩
      dsimp
      have h : ∃ v' : V, T.leaf v' = T.leaf v := ⟨v, rfl⟩
      rw [dif_pos h]
      have eq := Classical.choose_spec h
      rw [T.leaf.injective eq]⟩
  Finset.inf' valid hne (fun x => tree_cut_cost T x)
