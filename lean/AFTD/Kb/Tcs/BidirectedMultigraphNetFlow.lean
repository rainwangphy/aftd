import AFTD.Prelude

/-!
# bidirected_multigraph_net_flow

Topic: graphs   Node: e0053333c697

Provenance: formalization of a published result. Source: arXiv:2612.06685 (Every flow-admissible signed graph has a nowhere-zero 8-flow), Section 1: the net flow of an edge function at a vertex of a bidirected signed graph (an end directed away contributes φ(e), an end directed toward contributes −φ(e), both ends of a loop counted). The Lean takes the two end maps and the two end directions as separate functions rather than a bundled graph.

bidirected_multigraph_net_flow: with V E : Type*, [Fintype E], [DecidableEq V] implicit, takes, in this order, src tgt : E → V (the two ends of each edge), srcOut tgtOut : E → Bool (true when that end is directed away from its vertex), φ : E → ℤ and v : V, and returns the integer ∑ over all e : E of ((if src e = v then (if srcOut e then φ e else −φ e) else 0) + (if tgt e = v then (if tgtOut e then φ e else −φ e) else 0)). This is the net flow of φ at v: each edge end at v contributes φ e if it is directed away from v and −φ e if directed toward v, and a loop at v contributes with both of its ends.
-/

def bidirected_multigraph_net_flow {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (φ : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, ((if src e = v then (if srcOut e then φ e else -φ e) else 0)
    + (if tgt e = v then (if tgtOut e then φ e else -φ e) else 0))
