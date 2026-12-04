import AFTD.Prelude
import AFTD.Kb.Tcs.GroundedLaplacianNonnegativeSolution
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkHittingTimeIndex
import AFTD.Kb.Tcs.SimpleWalkMeanHit

/-!
# simple_walk_hitting_index_supersolution_certificate

Topic: graphs   Node: 36c5d85afc36

Provenance: helper lemma. Directed hitting times and distance layers for OP-2435, arXiv:2611.34295, section 3.

Every nonnegative multiple of the hitting-time index is bounded above by the half-sum of pairwise maxima of a matrix whose diagonal is nonnegative and whose off-target column Laplacian dominates the scaled vertex degrees.
-/

open Finset

theorem simple_walk_hitting_index_supersolution_certificate {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (s : ℚ) (hs : 0 ≤ s)
    (Q : V → V → ℚ) (hz : ∀ y, 0 ≤ Q y y)
    (hL : ∀ x y, x≠y → s*(G.degree x:ℚ) ≤ (G.degree x:ℚ)*Q x y-∑ v∈G.neighborFinset x,Q v y) :
    s*simple_walk_hitting_time_index G ≤ (∑ x, ∑ y, max (Q x y) (Q y x))/2 := by
  let H := simple_walk_mean_hit G
  have hpair (x y : V) : s*H x y ≤ Q x y := by
    apply sub_nonneg.mp
    apply grounded_laplacian_nonnegative_solution G hc y (fun v => Q v y-s*H v y)
    · have hh : H y y=0 := (simple_walk_mean_hit_dirichlet_rec G y hc).1
      simpa only [hh,mul_zero,sub_zero] using hz y
    · intro v hv
      have h := (simple_walk_mean_hit_dirichlet_rec G y hc).2 v hv
      change (G.degree v:ℚ)*H v y-(∑ i∈G.neighborFinset v,H i y)=(G.degree v:ℚ) at h
      rw [sum_sub_distrib, ← Finset.mul_sum]
      have hh := congrArg (s*·) h
      try dsimp only at hh
      linarith only [hL v y hv,hh]
  have hp (x y : V) : s*max (H x y) (H y x) ≤ max (Q x y) (Q y x) := by
    rw [mul_max_of_nonneg _ _ hs]
    exact max_le_max (hpair x y) (hpair y x)
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun x _ =>
    sum_le_sum (s := (univ : Finset V)) (fun y _ => hp x y))
  simp only [← Finset.mul_sum] at hsum
  change s*((∑ x,∑ y,max (H x y) (H y x))/2) ≤ _
  linarith only [hsum]
