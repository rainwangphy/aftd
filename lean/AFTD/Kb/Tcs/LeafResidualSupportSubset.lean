import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_residual_support_subset

Topic: combinatorics   Node: c937de90144a

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

The union of colors in the residual core is contained in the union of colors in the original core.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_residual_support_subset (F : Finset (Finset V)) (B Q : Finset V) :
    (TransversalLeaf.residual F B Q).biUnion id ⊆ F.biUnion id := by
  classical
  intro x hx
  simp only [Finset.mem_biUnion, id_eq] at hx ⊢
  obtain ⟨E, hE, hxE⟩ := hx
  simp only [TransversalLeaf.residual, Finset.mem_image, Finset.mem_filter] at hE
  obtain ⟨E₀, ⟨hE₀, _⟩, rfl⟩ := hE
  exact ⟨E₀, hE₀, (Finset.mem_sdiff.mp hxE).1⟩
