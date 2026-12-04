import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.HittingSpliceDenseTailSumComparison
import AFTD.Kb.Tcs.HittingSpliceDenseCorePotentialBound
import AFTD.Kb.Tcs.SimpleWalkPendantSpliceIndexDecomposition
import AFTD.Kb.Tcs.HittingSpliceDenseBranchBound
import AFTD.Kb.Tcs.HittingSpliceAbstractDecomposition
import AFTD.Kb.Tcs.SimpleWalkPendantRootAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantIntermediateAdditive
import AFTD.Kb.Tcs.SimpleWalkPendantArmCommute
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.HittingSpliceDenseTotalGainPositive

/-!
# simple_walk_hitting_time_index_dense_core_pendant_splice

Topic: graphs   Node: d089b86a405f

Provenance: helper lemma. Edge-rich core reduction toward OP-2435, arXiv:2611.34295, Section 3.

Let G be a connected simple graph on Fin p with p at least 2 and root r. Let 1 ≤ a ≤ b. If G has at least a+b+1 edges, replacing two disjoint pendant paths of lengths a and b attached at r by one pendant path of length a+b strictly increases the random-walk hitting-time index.
-/

theorem simple_walk_hitting_time_index_dense_core_pendant_splice
    (a b p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hp : 2 ≤ p) (hc : G.Connected)
    (hm : a+b+1 ≤ G.edgeFinset.card) :
    simple_walk_hitting_time_index
      (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)) <
    simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) G r) := by
  let H := simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r))
  let R := (Sum.inr (Sum.inr r) : Fin a ⊕ (Fin b ⊕ Fin p))
  let z := fun v : Fin p => (H R (.inr (.inr v))-H (.inr (.inr v)) R)/2
  have hz : z r = 0 := by simp [z,R]
  apply sub_pos.mp
  rw [simple_walk_pendant_splice_index_decomposition a b p G r ha (le_trans ha hab) hc]
  exact hitting_splice_dense_total_gain_positive a b p G.edgeFinset.card r z ha hab hp hm hz
