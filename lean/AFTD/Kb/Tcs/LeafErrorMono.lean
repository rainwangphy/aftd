import AFTD.Prelude
import AFTD.Kb.Tcs.LeafError

/-!
# leaf_error_mono

Topic: combinatorics   Node: f89e470b1c4d

Provenance: helper lemma. Finite independent marking reduction for arXiv:2612.00371v1, Conjecture 8.2.

If one core uses a subset of another core’s colors, its total quadratic visible-leaf error is no larger.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
open Finset TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem leaf_error_mono (s : ℕ) (F G L : Finset (Finset V))
    (h : F.biUnion id ⊆ G.biUnion id) :
    leaf_error s F L ≤ leaf_error s G L := by
  unfold leaf_error
  apply Finset.sum_le_sum
  intro B hB
  have hcard : ((B ∩ F.biUnion id).card : ℝ) ≤ (B ∩ G.biUnion id).card := by
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter_left h)
  have ha : 0 ≤ ((B ∩ F.biUnion id).card : ℝ) / s := by positivity
  have hb : 0 ≤ ((B ∩ G.biUnion id).card : ℝ) / s := by positivity
  have hab := div_le_div_of_nonneg_right hcard (show (0:ℝ) ≤ s by positivity)
  have hprod := mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hb ha)
  nlinarith
