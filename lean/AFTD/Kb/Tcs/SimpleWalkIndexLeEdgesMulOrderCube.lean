import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitLeVolumeMulDist
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_index_le_edges_mul_order_cube

Topic: graphs   Node: 63a194c36cde

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

For a connected finite graph on n vertices with m edges the hitting-time index is at most mn³.
-/

open Finset

theorem simple_walk_index_le_edges_mul_order_cube {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) :
    simple_walk_hitting_time_index G ≤ (G.edgeFinset.card : ℚ)*(Fintype.card V : ℚ)^3 := by
  let n := Fintype.card V
  let m : ℚ := G.edgeFinset.card
  have hd (x y : V) : (G.dist x y : ℚ) ≤ (n : ℚ) := by
    obtain ⟨p,hp,plen⟩ := hc.exists_path_of_dist x y
    have h := hp.length_lt
    rw [plen] at h
    exact_mod_cast h.le
  have hb (x y : V) : simple_walk_mean_hit G x y ≤ 2*m*n :=
    (simple_walk_mean_hit_le_volume_mul_dist G hc x y).trans
      (mul_le_mul_of_nonneg_left (hd x y) (by positivity))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (V))) (fun x _ =>
    Finset.sum_le_sum (s := (Finset.univ : Finset (V))) (fun y _ => max_le (hb x y) (hb y x)))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  change (∑ x : V, ∑ y : V, max (simple_walk_mean_hit G x y) (simple_walk_mean_hit G y x)) ≤ _ at hsum
  unfold simple_walk_hitting_time_index
  change _ ≤ m*(n : ℚ)^3
  linarith only [hsum]
