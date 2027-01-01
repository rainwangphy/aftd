import AFTD.Prelude
import AFTD.Kb.Tcs.DpsMultigraph

/-!
# dps_inc

Topic: algorithms   Node: 0a03a1ad1dbc

Provenance: formalization of a published result. Source: arXiv:2612.50921 Appendix D.2 (scout/2612-50921-better-perpetual-scheduling-5-4-approximate-bamboo-garden-t.md:3987)

An edge e is incident to a vertex x in G if x is the first or second endpoint of e.
-/

/-- Incidence of an edge e to a vertex x in a DpsMultigraph. -/
def dps_inc {V E : Type*} (G : DpsMultigraph V E) (e : E) (x : V) : Prop := G.fst e = x ∨ G.snd e = x
