import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteMarkingSingleLeafAverage
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_marking_const

Topic: combinatorics   Node: ba713eb15627

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

The expectation of a constant under independent marks is that constant.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_marking_const (s : ℕ) (K : Finset V) (c : ℝ) :
    TransversalLeaf.marking s K (fun _ => c) = c := by
  unfold TransversalLeaf.marking
  rw [← Finset.sum_mul]
  have h := TransversalLeaf.atom_sum (Real.exp (-(1/(s:ℝ)))) K
  unfold TransversalLeaf.atom at h
  rw [h, one_mul]
