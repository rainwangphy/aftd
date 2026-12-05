import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_residual_ignore_invisible

Topic: combinatorics   Node: 8e0bb9ea78e7

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Marks outside the union of core rows do not change the residual family.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_residual_ignore_invisible (F : Finset (Finset V)) (B Q : Finset V) :
    TransversalLeaf.residual F B Q =
      TransversalLeaf.residual F B (Q ∩ F.biUnion id) := by
  classical
  have hf : F.filter (fun E => Disjoint E Q) =
      F.filter (fun E => Disjoint E (Q ∩ F.biUnion id)) := by
    apply Finset.filter_congr
    intro E hE
    constructor
    · intro h
      exact h.mono_right Finset.inter_subset_left
    · intro h
      apply Finset.disjoint_left.mpr
      intro x hxE hxQ
      have hxF : x ∈ F.biUnion id := by
        simp only [Finset.mem_biUnion, id_eq]
        exact ⟨E, hE, hxE⟩
      exact (Finset.disjoint_left.mp h) hxE (Finset.mem_inter.mpr ⟨hxQ, hxF⟩)
  unfold TransversalLeaf.residual
  rw [hf]
