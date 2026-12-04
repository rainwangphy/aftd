import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndexDenseCorePendantSplice
import AFTD.Kb.Tcs.SimpleWalkIndexLeEdgesMulOrderCube
import AFTD.Kb.Tcs.SimpleWalkNearHalfLollipopLower
import AFTD.Kb.Tcs.TreeAttachPendantPathEdgeCountPositive
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex

/-!
# simple_walk_two_pendant_arms_excluded_large_order

Topic: graphs   Node: 8f62f6981e5e

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For a graph of order at least 512 with two positive pendant paths at one root, either joining the paths or replacing the graph by the balanced lollipop of the same order strictly increases its hitting-time index.
-/

theorem simple_walk_two_pendant_arms_excluded_large_order
    (a b p : ℕ) (G : SimpleGraph (Fin p)) [DecidableRel G.Adj] (r : Fin p)
    (ha : 1 ≤ a) (hab : a ≤ b) (hc : G.Connected) (hn : 512 ≤ p+a+b) :
    let n := p+a+b
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)
    simple_walk_hitting_time_index S <
      max (simple_walk_hitting_time_index (tree_attach_pendant_path (a+b) G r))
        (simple_walk_hitting_time_index (tree_attach_pendant_path (n-n/2)
          (⊤ : SimpleGraph (Fin ((n/2-1)+1))) 0)) := by
  classical
  let n := p+a+b
  let B := tree_attach_pendant_path b G r
  let S := tree_attach_pendant_path a B (.inr r)
  have hb : 1 ≤ b := by omega
  have hp : 0 < p := Nat.zero_lt_of_lt r.isLt
  by_cases hm : a+b+1 ≤ G.edgeFinset.card
  · have htwo : 2 ≤ p := by
      by_contra! h
      have hp1 : p=1 := by omega
      have bound := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin] at bound
      have hsize : p.choose 2 = 0 := by rw [hp1]; decide
      rw [hsize] at bound
      omega
    exact lt_max_of_lt_left (simple_walk_hitting_time_index_dense_core_pendant_splice a b p G r ha hab htwo hc hm)
  · apply lt_max_of_lt_right
    have hB : B.Connected := (tree_attach_pendant_path_geometry b G hc r).1
    have hS : S.Connected := (tree_attach_pendant_path_geometry a B hB (.inr r)).1
    have hsEdges : S.edgeFinset.card = G.edgeFinset.card+b+a := by
      rw [show S.edgeFinset.card = B.edgeFinset.card+a from tree_attach_pendant_path_edge_count_positive a B (.inr r) ha]
      rw [show B.edgeFinset.card = G.edgeFinset.card+b from tree_attach_pendant_path_edge_count_positive b G r hb]
    have horder : Fintype.card (Fin a ⊕ (Fin b ⊕ Fin p)) = n := by
      simp only [Fintype.card_sum,Fintype.card_fin]; dsimp [n]; omega
    have hmSmall : (S.edgeFinset.card : ℚ) < 2*(n : ℚ) := by
      exact_mod_cast (show S.edgeFinset.card < 2*n by dsimp [n]; omega)
    have hUpper := simple_walk_index_le_edges_mul_order_cube S hS
    rw [horder] at hUpper
    have h8 : 8 ≤ n := by dsimp [n]; omega
    have hlo := simple_walk_near_half_lollipop_lower n ((n/2-1)+1) (n-n/2) 0 h8 (by omega) (by omega) (by omega)
    have hnq : (512 : ℚ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℚ) < n := by linarith only [hnq]
    have hm' := mul_lt_mul_of_pos_right hmSmall (pow_pos hnpos 3)
    have hpow := mul_le_mul_of_nonneg_right hnq (show 0 ≤ (n : ℚ)^4 by positivity)
    change simple_walk_hitting_time_index S < _
    linarith only [hUpper,hlo,hm',hpow]
