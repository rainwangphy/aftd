import AFTD.Prelude
import AFTD.Kb.Tcs.IsBallIntersectionTwoColoring
import AFTD.Kb.Tcs.OddCoveringDelta
import AFTD.Kb.Tcs.BallIntersectionWeight

/-!
# op_4875_existence_q2_n2_mu1

Topic: information   Node: b5dc05079aeb

Provenance: helper lemma. arXiv:2612.49172 Sec. 8

There exists a subset C of (Fin 2 → Fin 2) satisfying is_ball_intersection_two_coloring 2 2 1 C.
-/

/-- Existence of a perfect coloring attaining the odd spectral covering bound for (q, n, mu) = (2, 2, 1). -/
theorem op_4875_existence_q2_n2_mu1 :
    ∃ C : Finset (Fin 2 → Fin 2), is_ball_intersection_two_coloring 2 2 1 C := by
  refine ⟨{(fun _ => 0), (fun _ => 1)}, ?_⟩
  unfold is_ball_intersection_two_coloring
  decide
