import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow

/-!
# bidirected_has_zero_mean_six_flow_lift

Topic: graphs   Node: 2c41da94dafd

Provenance: original. Related work: knowledgebase OP-3530

A bidirected multigraph with edge ends src, tgt : E → V, direction signs srcOut, tgtOut : E → Bool, and edge assignment f : E → ℤ admits a zero-mean six-flow lift if there exist six integer flows g : Fin 6 → E → ℤ such that for each i, the net flow of g_i at every vertex is 0, for each edge e and each i, g_i(e) is either f(e) or f(e) - 6, and the sum over all six flows at each edge is 0.
-/

/-- Existence of six integer flows g_1,...,g_6 each taking values in {f(e), f(e)-6} with sum zero on every edge. -/
def bidirected_has_zero_mean_six_flow_lift {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) : Prop :=
  ∃ g : Fin 6 → E → ℤ,
    (∀ (i : Fin 6) (v : V), bidirected_multigraph_net_flow src tgt srcOut tgtOut (g i) v = 0) ∧
    (∀ (i : Fin 6) (e : E), g i e = f e ∨ g i e = f e - 6) ∧
    (∀ e : E, ∑ i : Fin 6, g i e = 0)
