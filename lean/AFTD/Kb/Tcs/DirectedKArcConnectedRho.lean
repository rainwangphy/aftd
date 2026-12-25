import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedMultigraphInstance
import AFTD.Kb.Tcs.DirectedMultigraphLpOpt
import AFTD.Kb.Tcs.DirectedMultigraphOptVal

/-!
# directed_k_arc_connected_rho

Topic: approximation   Node: 1ca560ac9d96

Provenance: formalization of a published result. Source: arXiv:2311.09941

For a natural number `k : ℕ`, `directed_k_arc_connected_rho k` is the real supremum (sSup) of the ratios `directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k` over all instances `I : DirectedMultigraphInstance` such that `0 < directed_multigraph_lp_opt I k`.
-/

/-- The worst-case integrality gap rho_k of the directed k arc connected multisubgraph LP relaxation. -/
noncomputable def directed_k_arc_connected_rho (k : ℕ) : ℝ := sSup { r : ℝ | ∃ (I : DirectedMultigraphInstance), 0 < directed_multigraph_lp_opt I k ∧
    r = directed_multigraph_opt_val I k / directed_multigraph_lp_opt I k }
