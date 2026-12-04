import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkCutVertexAdditivity
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_cut_vertex_additivity_both

Topic: graphs   Node: e16e21519268

Provenance: helper lemma. Cut-vertex hitting-time additivity toward OP-2435, arXiv:2611.34295.

When every edge from S to its complement is incident to r in S, hitting times in both directions between u in S and v outside S add through r.
-/

theorem simple_walk_cut_vertex_additivity_both {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) (r u v : V) (hc : G.Connected)
    (hr : r ∈ S) (hu : u ∈ S) (hv : v ∉ S)
    (hcut : ∀ x ∈ S, x ≠ r → ∀ y ∉ S, ¬ G.Adj x y) :
    simple_walk_mean_hit G u v = simple_walk_mean_hit G u r + simple_walk_mean_hit G r v ∧
    simple_walk_mean_hit G v u = simple_walk_mean_hit G v r + simple_walk_mean_hit G r u := by
  classical
  constructor
  · exact simple_walk_cut_vertex_additivity G S r u v hc hr hu hv hcut
  · by_cases hur : u = r
    · subst u
      have hzero := (simple_walk_mean_hit_dirichlet_rec G r hc).1
      rw [hzero, add_zero]
    · let S' : Finset V := insert r Sᶜ
      have hr' : r ∈ S' := by simp [S']
      have hv' : v ∈ S' := by simp [S',hv]
      have hu' : u ∉ S' := by simp [S',hu,hur]
      have hcut' : ∀ x ∈ S', x ≠ r → ∀ y ∉ S', ¬ G.Adj x y := by
        intro x hx hxr y hy hxy
        have hxnot : x ∉ S := by simpa [S',hxr] using hx
        have hy' : y ≠ r ∧ y ∈ S := by simpa [S'] using hy
        exact (hcut y hy'.2 hy'.1 x hxnot) hxy.symm
      exact simple_walk_cut_vertex_additivity G S' r v u hc hr' hv' hu' hcut'
