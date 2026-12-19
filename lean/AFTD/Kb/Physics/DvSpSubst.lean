import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# dv_sp_subst

Topic: quantum_mechanics   Node: 18adca2726c6

Provenance: helper lemma. step towards dv_periodic_diamond_balanced_minimizer_le_32

Graft a series-parallel tree U at every leaf of H: leaf ↦ U, series and parallel recurse into both children.
-/

/-- Substitution of a tree U at every leaf of a series-parallel tree H. -/
def dv_sp_subst (H U : SeriesParallelTree) : SeriesParallelTree := match H with
  | .leaf => U
  | .series A B => .series (dv_sp_subst A U) (dv_sp_subst B U)
  | .parallel A B => .parallel (dv_sp_subst A U) (dv_sp_subst B U)
