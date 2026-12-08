import AFTD.Prelude

/-!
# branch_net_flow_rigid_at_connectivity_three

Topic: graphs   Node: 69409d3fa9b4

Provenance: helper lemma. arXiv:2612.06685, Appendix A

For any integers a, b in {5, -1}, c in {4, -2}, and l in {1, -5}, if a + b + c = 2 * l, then a + b + c = 2.
-/

/-- In a 3-edge-connected branch with residues 5, 5, 4 and loop residue 1, any integer lift with bound 5 forces net divergence 2. -/
theorem branch_net_flow_rigid_at_connectivity_three
    (a b c l : ℤ)
    (ha : a = 5 ∨ a = -1)
    (hb : b = 5 ∨ b = -1)
    (hc : c = 4 ∨ c = -2)
    (hl : l = 1 ∨ l = -5)
    (hdiv : a + b + c = 2 * l) :
    a + b + c = 2 := by
  omega
