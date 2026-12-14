import AFTD.Prelude
import AFTD.Kb.Tcs.MinAbelianCayleyHostOrder
import AFTD.Kb.Tcs.SquareGridZmodIsAbelianCayleyHost
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# square_grid_min_abelian_cayley_host_le

Topic: graphs   Node: 69ddaff18a8d

Provenance: formalization of a published result. Source: arXiv:2611.38607 Proposition 4.4

For all integers r ≥ 3, the minimum order of an abelian Cayley host for the square grid graph SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r is at most r * (r + 2).
-/

/-- Proposition 4.4 of arXiv:2611.38607: the minimum order of an abelian Cayley host of the square grid graph P_r □ P_r is at most r(r+2) for all r ≥ 3. -/
theorem square_grid_min_abelian_cayley_host_le (r : ℕ) (hr : 3 ≤ r) :
    min_abelian_cayley_host_order (SimpleGraph.pathGraph r □ SimpleGraph.pathGraph r) ≤ r * (r + 2) := by
  have : NeZero (r * (r + 2)) := ⟨by positivity⟩
  apply Nat.sInf_le
  exact ⟨ZMod (r * (r + 2)), inferInstance, inferInstance, ZMod.card _, square_grid_zmod_is_abelian_cayley_host r hr⟩
