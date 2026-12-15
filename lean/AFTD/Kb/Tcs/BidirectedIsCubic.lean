import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_is_cubic

Topic: graphs   Node: 70a5dd92a794

Provenance: formalization of a published result. Source: OP-3587

A bidirected multigraph G on vertex type V and finite edge type E with decidable equality on V is cubic if every vertex has degree 3, that is, exactly 3 edges are incident to each vertex.
-/

/-- A bidirected multigraph is cubic if every vertex has degree 3. -/
def bidirected_is_cubic {V E : Type*} [Fintype E] [DecidableEq V]
    (G : BidirectedMultigraph V E) : Prop := ∀ v : V, (Finset.univ.filter fun e => G.src e = v ∨ G.tgt e = v).card = 3
