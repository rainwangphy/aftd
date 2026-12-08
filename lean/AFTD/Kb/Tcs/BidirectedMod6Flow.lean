import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedIncidence

/-!
# bidirected_mod6_flow

Topic: graphs   Node: f941d051ccb4

Provenance: formalization of a published result. Source: arXiv:2612.06685

For a bidirected multigraph G on vertices V and finite edges E, a function f : E → ZMod 6 is a modular flow if for every vertex v : V, the sum over all edges e of (bidirected_incidence G e v : ZMod 6) * f e equals 0 in ZMod 6.
-/

/-- A function f : E → ZMod 6 is a modular flow if the sum over edges of (incidence cast to ZMod 6) * f(e) vanishes at every vertex. -/
def bidirected_mod6_flow {V E : Type*} [DecidableEq V] [Fintype E] (G : BidirectedMultigraph V E) (f : E → ZMod 6) : Prop := ∀ v : V, (∑ e : E, (bidirected_incidence G e v : ZMod 6) * f e) = 0
