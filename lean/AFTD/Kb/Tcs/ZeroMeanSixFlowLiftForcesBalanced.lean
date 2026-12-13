import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedHasZeroMeanSixFlowLift
import AFTD.Kb.Tcs.CongruentIntegerFlowLiftForcesBalancedModSixFlow
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# zero_mean_six_flow_lift_forces_balanced

Topic: graphs   Node: d6d67ea89636

Provenance: helper lemma. folklore

If an edge assignment f on a finite bidirected multigraph admits a zero-mean six-flow lift, then the number of negative edges (edges with srcOut e = tgtOut e) where f is odd must be even.
-/

/-- Existence of a zero-mean six-flow lift forces the balance condition on f. -/
theorem zero_mean_six_flow_lift_forces_balanced {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (h : bidirected_has_zero_mean_six_flow_lift src tgt srcOut tgtOut f) :
    Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card := by
  obtain ⟨g, hflow, hval, hsum⟩ := h
  refine congruent_integer_flow_lift_forces_balanced_mod_six_flow src tgt srcOut tgtOut f (g 0) (hflow 0) ?_
  intro e
  rcases hval 0 e with h | h
  · rw [h]; simp
  · rw [h]; norm_num
