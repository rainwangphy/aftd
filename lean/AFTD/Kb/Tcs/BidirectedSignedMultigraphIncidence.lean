import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedMultigraph

/-!
# bidirected_signed_multigraph_incidence

Topic: graphs   Node: bf0ec72d5b03

Provenance: formalization of a published result. Source: arXiv:2612.06685, Section 2

The net signed incidence of an edge e at a vertex v is the sum of the direction signs of all ends of e that are incident to v.
-/

/-- The net signed incidence of edge e at vertex v in a bidirected signed multigraph. -/
def bidirected_signed_multigraph_incidence {V E : Type*} [DecidableEq V]
    (G : BidirectedSignedMultigraph V E) (e : E) (v : V) : ℤ := (if G.end1 e = v then G.dir1 e else 0) + (if G.end2 e = v then G.dir2 e else 0)
