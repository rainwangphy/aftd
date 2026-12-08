import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_incidence

Topic: graphs   Node: befa064b618b

Provenance: formalization of a published result. Source: arXiv:2612.06685

The incidence coefficient of edge e at vertex v in a bidirected multigraph G is the sum of directions of the ends of e incident to v.
-/

/-- The net incidence coefficient of edge e at vertex v in a bidirected multigraph. -/
def bidirected_incidence {V E : Type*} [DecidableEq V] (G : BidirectedMultigraph V E) (e : E) (v : V) : Int := (if G.src e = v then G.srcDir e else 0) + (if G.tgt e = v then G.tgtDir e else 0)
