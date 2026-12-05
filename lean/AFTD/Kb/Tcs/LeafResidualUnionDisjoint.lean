import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_residual_union_disjoint

Topic: combinatorics   Node: 77d0eeb5e0c5

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

If the selected leaf is disjoint from the remaining leaves, residualizing the combined family preserves those leaves unchanged.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_residual_union_disjoint (F L : Finset (Finset V)) (B Q : Finset V)
    (hQ : Q ⊆ B) (hL : ∀ E ∈ L, Disjoint E B) :
    TransversalLeaf.residual (F ∪ L) B Q = TransversalLeaf.residual F B Q ∪ L := by
  classical
  have hf : L.filter (fun E => Disjoint E Q) = L := by
    apply Finset.filter_eq_self.mpr
    intro E hE
    exact (hL E hE).mono_right hQ
  have him : L.image (fun E => E \ B) = L := by
    calc
      _ = L.image id := Finset.image_congr (by
        intro E hE
        exact Finset.sdiff_eq_self_of_disjoint (hL E hE))
      _ = L := Finset.image_id'
  simp only [TransversalLeaf.residual, Finset.filter_union, Finset.image_union, hf, him]
