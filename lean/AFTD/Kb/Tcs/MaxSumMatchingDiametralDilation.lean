import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSumMatchingPairwiseMidpoints
import AFTD.Kb.Tcs.BallExpansionInversePower

/-!
# max_sum_matching_diametral_dilation

Topic: combinatorics   Node: bb8f26cbecb1

Provenance: helper lemma. Upper bound for the sharp dilation theorem on OP-4871. The classical finite-dimensional ball expansion inequality in On some covering and intersection properties in Minkowski spaces, Theorem 1, also implies the estimate by restricting to the affine span of the centres.

In any real normed space, let n be at least two, and label 2n distinct points by pairs in Fin n times Bool. If no permutation of those labels increases the sum of the n paired distances, some point z has n times its distance to each midpoint at most (n−1) times the corresponding paired distance.
-/

theorem max_sum_matching_diametral_dilation (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (hn : 2 ≤ n)
    (p : Fin n × Bool → E) (hp : Function.Injective p)
    (hmax : ∀ σ : Equiv.Perm (Fin n × Bool),
      (∑ i : Fin n, ‖p (σ (i,false)) - p (σ (i,true))‖) ≤
        ∑ i : Fin n, ‖p (i,false) - p (i,true)‖) :
    ∃ z : E, ∀ i : Fin n,
      (n : ℝ) * ‖z - (1 / 2 : ℝ) • (p (i,false) + p (i,true))‖ ≤
        ((n : ℝ) - 1) * ‖p (i,false) - p (i,true)‖ := by
  let c := fun i => (1 / 2 : ℝ) • (p (i,false) + p (i,true))
  let r := fun i => ‖p (i,false) - p (i,true)‖ / 2
  have hr (i) : 0 < r i := by
    apply half_pos
    exact norm_sub_pos_iff.mpr (hp.ne (by simp))
  have h := ball_expansion_inverse_power E n hn c r hr
    (max_sum_matching_pairwise_midpoints E n p hmax)
  dsimp only at h
  refine ⟨_, fun i => (h i).trans (le_of_eq ?_)⟩
  dsimp only [r]
  ring
