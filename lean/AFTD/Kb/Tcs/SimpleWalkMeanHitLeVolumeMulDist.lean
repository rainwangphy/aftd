import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitEdgeDropLe
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_mean_hit_le_volume_mul_dist

Topic: graphs   Node: c4a70773481a

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

The directed hitting time between two vertices is at most twice the number of edges times their graph distance.
-/

theorem simple_walk_mean_hit_le_volume_mul_dist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (u t : V) :
    simple_walk_mean_hit G u t ≤ 2*(G.edgeFinset.card : ℚ)*(G.dist u t : ℚ) := by
  let H := fun x => simple_walk_mean_hit G x t
  let M : ℚ := G.edgeFinset.card
  have hw {v w : V} (p : G.Walk v w) : H v - H w ≤ 2*M*(p.length : ℚ) := by
    induction p with
    | nil => simp
    | cons h p ih =>
      have he := simple_walk_mean_hit_edge_drop_le G hc t _ _ h
      change H _ - H _ ≤ 2*M at he
      rw [SimpleGraph.Walk.length_cons, Nat.cast_succ]
      linarith only [he,ih]
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u t
  have h := hw p
  have ht : H t = 0 := (simple_walk_mean_hit_dirichlet_rec G t hc).1
  simpa only [ht,sub_zero,hp] using h
