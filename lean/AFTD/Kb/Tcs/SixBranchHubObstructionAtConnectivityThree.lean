import AFTD.Prelude
import AFTD.Kb.Tcs.BranchNetFlowRigidAtConnectivityThree

/-!
# six_branch_hub_obstruction_at_connectivity_three

Topic: graphs   Node: d513846bd13c

Provenance: helper lemma. arXiv:2612.06685, Appendix A

Given four functions a, b, c, l : Fin 6 → ℤ, if for every j in Fin 6 we have (a j = 5 ∨ a j = -1), (b j = 5 ∨ b j = -1), (c j = 4 ∨ c j = -2), (l j = 1 ∨ l j = -5), and a j + b j + c j = 2 * l j, then ∑ j : Fin 6, (a j + b j + c j) = 12.
-/

/-- Across six symmetric 3-edge-connected branches, the total net divergence at the hub vertex is identically 12. -/
theorem six_branch_hub_obstruction_at_connectivity_three
    (a b c l : Fin 6 → ℤ)
    (ha : ∀ j, a j = 5 ∨ a j = -1)
    (hb : ∀ j, b j = 5 ∨ b j = -1)
    (hc : ∀ j, c j = 4 ∨ c j = -2)
    (hl : ∀ j, l j = 1 ∨ l j = -5)
    (hdiv : ∀ j, a j + b j + c j = 2 * l j) :
    ∑ j : Fin 6, (a j + b j + c j) = 12 := by
  have h : ∀ j : Fin 6, a j + b j + c j = 2 := fun j =>
    branch_net_flow_rigid_at_connectivity_three (a j) (b j) (c j) (l j)
      (ha j) (hb j) (hc j) (hl j) (hdiv j)
  simp [h]
