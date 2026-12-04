import AFTD.Prelude
import AFTD.Kb.Tcs.GroundedLaplacianZeroSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_index_scaled_matrix_exact

Topic: graphs   Node: 37547b90bbce

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

An exact rational scaled Dirichlet matrix certifies the hitting-time index by its symmetric half-sum of entrywise maxima.
-/

open Finset

theorem simple_walk_index_scaled_matrix_exact {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (s : ℚ) (hs : 0 ≤ s)
    (Q : V → V → ℚ) (hz : ∀ y, Q y y=0)
    (hL : ∀ x y, x≠y → (G.degree x:ℚ)*Q x y-(∑ v∈G.neighborFinset x,Q v y)=s*(G.degree x:ℚ)) :
    s*simple_walk_hitting_time_index G = (∑ x, ∑ y, max (Q x y) (Q y x))/2 := by
  let H := simple_walk_mean_hit G
  have hpair (x y : V) : Q x y=s*H x y := by
    apply sub_eq_zero.mp
    apply grounded_laplacian_zero_solution G y (fun v => Q v y-s*H v y) hc
    · have hh : H y y=0 := (simple_walk_mean_hit_dirichlet_rec G y hc).1
      simp [hz,hh]
    · intro u hu
      have h := (simple_walk_mean_hit_dirichlet_rec G y hc).2 u hu
      change (G.degree u:ℚ)*H u y-(∑ v∈G.neighborFinset u,H v y)=(G.degree u:ℚ) at h
      simp only [sum_sub_distrib,← Finset.mul_sum]
      have hh := congrArg (s*·) h
      try dsimp only at hh
      linarith only [hL u y hu,hh]
  simp only [hpair,← mul_max_of_nonneg _ _ hs,← Finset.mul_sum]
  change s*((∑ x,∑ y,max (H x y) (H y x))/2)=_
  ring
