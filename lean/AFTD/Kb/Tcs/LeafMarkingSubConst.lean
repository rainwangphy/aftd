import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteMarkingSingleLeafAverage
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_marking_sub_const

Topic: combinatorics   Node: c93417ce00b2

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

Subtracting a constant from a marked payoff subtracts it from the marked expectation.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_marking_sub_const (s : ℕ) (K : Finset V) (f : Finset V → ℝ) (c : ℝ) :
    TransversalLeaf.marking s K (fun Q => f Q - c) =
      TransversalLeaf.marking s K f - c := by
  unfold TransversalLeaf.marking
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h := TransversalLeaf.atom_sum (Real.exp (-(1/(s:ℝ)))) K
  unfold TransversalLeaf.atom at h
  rw [h, one_mul]
