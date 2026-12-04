import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_mean_hit_eq_of_laplacian

Topic: graphs   Node: 3aac2fc1990b

Provenance: helper lemma. step towards lollipop_maximizes_hitting_time_index

Let G be a connected finite simple graph and t a vertex. If h : V → ℚ vanishes at t and satisfies deg(u)*h(u) − sum over neighbours v of u of h(v) = deg(u) for every u ≠ t, then h(u) = simple_walk_mean_hit G u t for every u.
-/

/-- The grounded Laplacian Dirichlet problem on a connected graph has at most one solution: any h vanishing at t and satisfying the random-walk recurrence elsewhere is the mean hitting time. -/
theorem simple_walk_mean_hit_eq_of_laplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t : V) (h : V → ℚ)
    (hconn : G.Connected) (ht : h t = 0)
    (hrec : ∀ u, u ≠ t →
      (G.degree u : ℚ) * h u - ∑ v ∈ G.neighborFinset u, h v = (G.degree u : ℚ)) :
    ∀ u, simple_walk_mean_hit G u t = h u := by
  have hsol := simple_walk_mean_hit_dirichlet_rec G t hconn
  have hz : ∀ u, simple_walk_mean_hit G u t-h u = 0 := by
    apply grounded_laplacian_zero_solution G t (fun u => simple_walk_mean_hit G u t-h u) hconn
    · simp [hsol.1, ht]
    · intro u hu
      have h1 := hsol.2 u hu
      have h2 := hrec u hu
      simp only [Finset.sum_sub_distrib]
      linarith
  intro u
  exact sub_eq_zero.mp (hz u)
