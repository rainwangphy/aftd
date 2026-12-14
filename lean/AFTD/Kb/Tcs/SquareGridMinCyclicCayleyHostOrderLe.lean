import AFTD.Prelude
import AFTD.Kb.Tcs.MinCyclicCayleyHostOrder
import AFTD.Kb.Tcs.SquareGridZmodIsAbelianCayleyHost
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# square_grid_min_cyclic_cayley_host_order_le

Topic: graphs   Node: b06b710974b8

Provenance: formalization of a published result. Source: arXiv:2611.38607 Proposition 4.4

For any integer r >= 3, the minimum order of a cyclic Cayley host for the r-by-r square grid graph P_r box P_r is at most r * (r + 2).
-/

/-- The minimum cyclic Cayley host order of the r-by-r square grid graph is at most r * (r + 2). -/
theorem square_grid_min_cyclic_cayley_host_order_le (r : ℕ) (hr : 3 ≤ r) : min_cyclic_cayley_host_order (SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r) ≤ r * (r + 2) := by
  dsimp [min_cyclic_cayley_host_order]
  apply Nat.sInf_le
  refine ⟨?_, square_grid_zmod_is_abelian_cayley_host r hr⟩
  have : 0 < r := by omega
  positivity
