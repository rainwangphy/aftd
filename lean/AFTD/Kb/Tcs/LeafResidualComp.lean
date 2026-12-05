import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_residual_comp

Topic: combinatorics   Node: 425d002a8bf6

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Residualizing two disjoint leaf color sets in sequence equals residualizing their union with the union of their marks.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_residual_comp (F : Finset (Finset V)) (B C Q R : Finset V)
    (hBC : Disjoint B C) (hR : R ⊆ C) :
    TransversalLeaf.residual (TransversalLeaf.residual F B Q) C R =
      TransversalLeaf.residual F (B ∪ C) (Q ∪ R) := by
  classical
  ext X
  simp only [TransversalLeaf.residual, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨Y, ⟨⟨E, ⟨hE, hEQ⟩, rfl⟩, hYR⟩, rfl⟩
    refine ⟨E, ⟨hE, ?_⟩, ?_⟩
    · rw [Finset.disjoint_union_right]
      refine ⟨hEQ, ?_⟩
      apply Finset.disjoint_left.mpr
      intro x hxE hxR
      have hxC : x ∈ C := hR hxR
      have hxB : x ∉ B := fun hx => (Finset.disjoint_left.mp hBC) hx hxC
      exact (Finset.disjoint_left.mp hYR) (Finset.mem_sdiff.mpr ⟨hxE, hxB⟩) hxR
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
  · rintro ⟨E, ⟨hE, hEQR⟩, rfl⟩
    have hEQ : Disjoint E Q := (Finset.disjoint_union_right.mp hEQR).1
    have hER : Disjoint E R := (Finset.disjoint_union_right.mp hEQR).2
    refine ⟨E \ B, ⟨⟨E, ⟨hE, hEQ⟩, rfl⟩, ?_⟩, ?_⟩
    · exact hER.mono_left Finset.sdiff_subset
    · ext x
      simp only [Finset.mem_sdiff, Finset.mem_union]
      tauto
