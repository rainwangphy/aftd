import AFTD.Prelude
import AFTD.Kb.Tcs.DPCover
import AFTD.Kb.Tcs.DpIsColoring

/-!
# dp_color_function

Topic: graphs   Node: f77c8f04e4f5

Provenance: formalization of a published result. Source: arXiv:2612.22875 Section 1.2

The DP color function $P_{DP}(G, m)$ of a finite simple graph $G$ is the infimum over all full $m$-fold covers $C$ of the number of valid DP colorings under $C$.
-/

open scoped Classical in
/-- The DP color function P_DP(G, m) is the minimum number of DP colorings over all full m-fold covers. -/
noncomputable def dp_color_function {V : Type*} [Fintype V] (G : SimpleGraph V) (m : ℕ) : ℕ := ⨅ C : DPCover G m, (Finset.univ.filter (fun c : V → Fin m => dp_is_coloring C c)).card
