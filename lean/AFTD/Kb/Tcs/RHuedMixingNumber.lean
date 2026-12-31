import AFTD.Prelude
import AFTD.Kb.Tcs.RHuedReconfigurationGraph
import AFTD.Kb.Tcs.IsRHuedColoring

/-!
# r_hued_mixing_number

Topic: graphs   Node: 961e375fdf7c

Provenance: formalization of a published result. Source: arXiv:2612.46373 Sec. 1

For a finite simple graph G and parameter r, the (k,r)-coloring reconfiguration threshold m_r(G) is the least positive integer K such that the (k,r)-coloring reconfiguration graph R_k^r(G) is nonempty and connected for all k >= K.
-/

/-- The (k,r)-coloring reconfiguration threshold m_r(G) is the least positive integer K such that R_k^r(G) is connected for all k >= K. -/
noncomputable def r_hued_mixing_number {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ) : ℕ := sInf { K : ℕ | 1 ≤ K ∧ ∀ k ≥ K, (r_hued_reconfiguration_graph G k r).Connected }
