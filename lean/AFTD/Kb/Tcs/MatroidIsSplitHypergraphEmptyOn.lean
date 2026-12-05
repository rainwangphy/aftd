import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIsSplitHypergraph

/-!
# matroid_is_split_hypergraph_emptyOn

Topic: combinatorics   Node: 418e4eecb095

Provenance: helper lemma. sanity lemma for matroid_is_split_hypergraph (OP-3030)

The empty matroid Matroid.emptyOn α on any type α satisfies matroid_is_split_hypergraph (one empty part, no hyperedges).
-/

theorem matroid_is_split_hypergraph_emptyOn (α : Type*) :
    matroid_is_split_hypergraph (Matroid.emptyOn α) := by
  refine ⟨inferInstance, 0, fun _ => ∅, fun _ => by simp, fun i j h => absurd (Fin.ext (by have := i.2; have := j.2; omega)) h,
    by simp, ?_, ⟨0, 0, Fin.elim0, Fin.elim0, by simp, fun l => l.elim0, fun l => l.elim0,
      fun l => l.elim0, ?_⟩, fun i h => absurd (Fin.ext (by have := i.2; simp)) h⟩
  · intro B hB
    simp only [Matroid.emptyOn_ground, Set.subset_empty_iff] at hB
    subst hB
    simp [Matroid.emptyOn_isBase_iff]
  · intro B hB
    simp only [Set.subset_empty_iff] at hB
    subst hB
    simp
