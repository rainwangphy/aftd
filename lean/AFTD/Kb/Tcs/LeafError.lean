import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonLeafCoreObjective

/-!
# leaf_error

Topic: combinatorics   Node: 4eca693520f8

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

The total quadratic error over the disjoint leaves.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def leaf_error (s : ℕ) (F L : Finset (Finset V)) : ℝ := ∑ B ∈ L, ((((B ∩ F.biUnion id).card : ℝ) / s) ^ 2) / 2
