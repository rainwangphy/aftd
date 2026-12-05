import AFTD.Prelude

/-!
# leaf_first_step_distance

Topic: graphs   Node: 3d2639ddc92e

Provenance: helper lemma. A shortest-walk step for the terminal-rooted reconstruction route to arXiv:2612.02091v1, Conjecture 4.4.

In a connected finite graph, every shortest route from a degree-one vertex to a different vertex starts at its unique neighbor, so the distance is one plus the distance from that neighbor.
-/

open Finset SimpleGraph
open scoped Classical
set_option maxHeartbeats 1000000

lemma leaf_first_step_distance_unique_neighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (h x : V) (hdeg : G.degree h = 1) (hx : G.Adj h x) (y : V) (hy : G.Adj h y) : y = x := by
  have hcard : #(G.neighborFinset h) = 1 := by rw [card_neighborFinset_eq_degree, hdeg]
  have hxmem : x ∈ G.neighborFinset h := by simp [hx]
  have hymem : y ∈ G.neighborFinset h := by simp [hy]
  obtain ⟨z, hz⟩ := card_eq_one.mp hcard
  rw [hz] at hxmem hymem
  simp only [mem_singleton] at hxmem hymem
  rw [hymem, hxmem]

theorem leaf_first_step_distance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected)
    (h x y : V) (hdeg : G.degree h = 1) (hx : G.Adj h x) (hne : h ≠ y) :
    G.dist h y = 1 + G.dist x y := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist h y
  match p, hp with
  | .nil, hp => exact False.elim (hne rfl)
  | .cons hadj p', hp =>
    have hw : x = _ := (leaf_first_step_distance_unique_neighbor G h x hdeg hx _ hadj).symm
    cases hw
    have h1 : G.dist x y ≤ p'.length := SimpleGraph.dist_le p'
    have hlen : (Walk.cons hadj p').length = p'.length + 1 := Walk.length_cons hadj p'
    have hle : 1 + G.dist x y ≤ G.dist h y := by
      rw [← hp, hlen]
      omega
    have hge : G.dist h y ≤ 1 + G.dist x y := by
      have hdist_hx : G.dist h x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hx
      have htri : G.dist h y ≤ G.dist h x + G.dist x y := hc.dist_triangle (u := h) (v := x) (w := y)
      omega
    omega
