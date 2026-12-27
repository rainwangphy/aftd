import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrthogonalArray
import AFTD.Kb.Tcs.IsParallelClass

/-!
# is_resolvable_transversal_design

Topic: combinatorics   Node: a89fc8409acb

Provenance: formalization of a published result. Source: scout/2612-40199-a-lower-bound-for-the-existence-of-oa-3-5-v.md:154-156

A resolvable transversal design RTD(2, k, n) on alphabet α is a transversal design TD(2, k, n) whose block set A can be partitioned into n parallel classes.
-/

/-- A resolvable transversal design RTD(2, k, n) partitioned into n parallel classes. -/
def is_resolvable_transversal_design (k n : ℕ) {α : Type*} (A : Set (Fin k → α)) : Prop :=
  is_orthogonal_array 2 A ∧
  ∃ P : Fin n → Set (Fin k → α),
    (∀ j, is_parallel_class (P j)) ∧
    (∀ r ∈ A, ∃! j, r ∈ P j) ∧
    (∀ j, P j ⊆ A)
