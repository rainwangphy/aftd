import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_marking_mono

Topic: combinatorics   Node: ca58e360d893

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

The independent-mark expectation preserves a pointwise inequality on the subsets of the marking set.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_marking_mono (s : ℕ) (K : Finset V) (f g : Finset V → ℝ)
    (h : ∀ Q ⊆ K, f Q ≤ g Q) :
    TransversalLeaf.marking s K f ≤ TransversalLeaf.marking s K g := by
  have hu : Real.exp (-(1/(s:ℝ))) ≤ 1 := by
    have hneg : -(1/(s:ℝ)) ≤ 0 := neg_nonpos.mpr (div_nonneg (by norm_num) (Nat.cast_nonneg s))
    simpa using Real.exp_le_exp.mpr hneg
  unfold TransversalLeaf.marking
  apply Finset.sum_le_sum
  intro Q hQ
  apply mul_le_mul_of_nonneg_left (h Q (Finset.mem_powerset.mp hQ))
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _) (pow_nonneg (Real.exp_pos _).le _)
