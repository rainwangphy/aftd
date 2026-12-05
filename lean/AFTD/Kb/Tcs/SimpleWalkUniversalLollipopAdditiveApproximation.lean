import AFTD.Prelude
import AFTD.Kb.Tcs.LollipopEdgeDensityParameter
import AFTD.Kb.Tcs.SimpleWalkIndexLeLollipopProxy
import AFTD.Kb.Tcs.SimpleWalkLollipopLeadingLowerBound
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_universal_lollipop_additive_approximation

Topic: graphs   Node: 8070639ebade

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

At every positive order one lollipop has hitting-time index within 2n⁴ of the index of every connected graph of that order. Choose a best lollipop after matching each individual graph to its edge-density range.
-/

open Finset

private theorem simple_walk_graph_le_some_lollipop_additive
    (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hc : G.Connected) (hn : 1 ≤ n) :
    ∃ k : ℕ, k+1 ≤ n ∧ simple_walk_hitting_time_index G ≤
      simple_walk_hitting_time_index (tree_attach_pendant_path (n-(k+1)) (⊤ : SimpleGraph (Fin (k+1))) 0) +
        2*(n : ℚ)^4 := by
  classical
  let m := G.edgeFinset.card
  have hm0 := hc.card_vert_le_card_edgeSet_add_one
  have hm1 := G.card_edgeFinset_le_card_choose_two
  rw [Fintype.card_fin] at hm1
  have hlow : n ≤ m+1 := by simpa only [Nat.card_eq_fintype_card,Fintype.card_fin,SimpleGraph.edgeFinset_card,m] using hm0
  obtain ⟨p,hp,hpn,hfit,hmx⟩ := lollipop_edge_density_parameter n m hn hlow hm1
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  refine ⟨k,hpn,?_⟩
  let p := k+1
  let t := n-p
  have hnpt : n=p+t := by dsimp [p,t]; omega
  have hhi := simple_walk_index_le_lollipop_proxy n p t G hc hp hnpt hfit hmx
  have hlo := simple_walk_lollipop_leading_lower_bound p t (0 : Fin (k+1))
  exact hhi.trans (add_le_add_left hlo (2*(n:ℚ)^4))

theorem simple_walk_universal_lollipop_additive_approximation (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, k+1 ≤ n ∧ ∀ G : SimpleGraph (Fin n), G.Connected →
      simple_walk_hitting_time_index G ≤ simple_walk_hitting_time_index
        (tree_attach_pendant_path (n-(k+1)) (⊤ : SimpleGraph (Fin (k+1))) 0) + 2*(n : ℚ)^4 := by
  classical
  let index (k : ℕ) := simple_walk_hitting_time_index
    (tree_attach_pendant_path (n-(k+1)) (⊤ : SimpleGraph (Fin (k+1))) 0)
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range n) index
    (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨k,by have := Finset.mem_range.mp hk; omega,?_⟩
  intro G hc
  obtain ⟨j,hj,h⟩ := simple_walk_graph_le_some_lollipop_additive n G hc hn
  have h2 : index j ≤ index k := hmax j (Finset.mem_range.mpr (by omega))
  change simple_walk_hitting_time_index G ≤ index j+2*(n : ℚ)^4 at h
  change simple_walk_hitting_time_index G ≤ index k+2*(n : ℚ)^4
  linarith only [h,h2]
