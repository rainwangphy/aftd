import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSub
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowMulLeft
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_multigraph_congruent_six_flow_lift_of_binary_solution

Topic: graphs   Node: b53c2eb98039

Provenance: helper lemma. step towards five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift

Given a bidirected multigraph, a function f : E → ℤ with 1 ≤ f e ≤ 5 for all e, and a binary function x : E → ℤ with x e ∈ {0, 1} such that the net flow of f at every vertex v is 6 * (net flow of x at v), the function φ e = f e - 6 * x e is an integer flow (net flow 0 at every vertex) satisfying 1 ≤ |φ e| ≤ 5 and 6 ∣ φ e - f e for every edge e.
-/

/-- Given a nowhere-zero Z/6Z-flow f with 1 ≤ f e ≤ 5 and a binary assignment x : E → {0, 1} with net_flow f = 6 * net_flow x, the assignment φ e = f e - 6 * x e is an integer flow congruent to f mod 6 with 1 ≤ |φ e| ≤ 5. -/
theorem bidirected_multigraph_congruent_six_flow_lift_of_binary_solution
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (x : E → ℤ) (hx : ∀ e, x e = 0 ∨ x e = 1)
    (hdiv : ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v =
      6 * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v) :
    ∃ φ : E → ℤ,
      (∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0) ∧
      ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ 5 ∧ (6 : ℤ) ∣ φ e - f e := by
  refine ⟨fun e => f e - 6 * x e, ?_, ?_⟩
  · intro v
    have h1 : bidirected_multigraph_net_flow src tgt srcOut tgtOut (fun e => f e - 6 * x e) v
        = bidirected_multigraph_net_flow src tgt srcOut tgtOut f v
          - 6 * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
      unfold bidirected_multigraph_net_flow
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [h1, hdiv v]
    ring
  · intro e
    have h := hf e
    show 1 ≤ |f e - 6 * x e| ∧ |f e - 6 * x e| ≤ 5 ∧ (6 : ℤ) ∣ f e - 6 * x e - f e
    rcases hx e with h0 | h0
    · have e1 : f e - 6 * x e = f e := by rw [h0]; ring
      rw [e1, abs_of_pos (by omega)]
      exact ⟨h.1, h.2, by simp⟩
    · have e1 : f e - 6 * x e = f e - 6 := by rw [h0]; ring
      rw [e1, abs_of_neg (by omega)]
      exact ⟨by omega, by omega, ⟨-1, by ring⟩⟩
