import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIsSimple
import AFTD.Kb.Tcs.MatroidHasCoherent2Coloring
import AFTD.Kb.Tcs.Order

/-!
# coherent_2_coloring_of_indep

Topic: combinatorics   Node: 357fe607a689

Provenance: original. Related work: arXiv:2612.26857 Sec. 7, open question 3

Let $M$ be a simple matroid on ground set $E$ and let $x, y \in E$. If $E \setminus \{x\}$ is an independent set of $M$, then $M$ admits a coherent 2-coloring with respect to $\{x\}$ and $\{y\}$.
-/

/-- If E \ {x} is independent in a simple matroid M, then a coherent 2-coloring with respect to {x} and {y} exists. -/
theorem coherent_2_coloring_of_indep {α : Type*} (M : Matroid α)
    (h_simple : matroid_is_simple M)
    (x y : α) (hx : x ∈ M.E) (hy : y ∈ M.E)
    (hx_ind : M.Indep (M.E \ {x})) :
    matroid_has_coherent_2_coloring M x y := by
  have hx_single : M.Indep {x} := by
    rw [Matroid.indep_singleton]
    refine ⟨?_, hx⟩
    intro h_loop
    have h_circ : M.IsCircuit {x} := Matroid.singleton_isCircuit.mpr h_loop
    have h_card := h_simple {x} h_circ
    simp only [Set.encard_singleton] at h_card
    norm_num at h_card

  unfold matroid_has_coherent_2_coloring
  refine ⟨M.E \ {x}, {x}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hx)
  · exact disjoint_sdiff_self_left
  · rw [sdiff_idem]
    exact hx_ind
  · apply hx_ind.subset
    exact Set.sdiff_subset
  · simp only [Set.sdiff_self]
    exact M.empty_indep
  · apply hx_single.subset
    exact Set.sdiff_subset
