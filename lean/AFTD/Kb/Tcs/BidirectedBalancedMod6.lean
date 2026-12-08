import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_balanced_mod6

Topic: graphs   Node: 6e385c9904b1

Provenance: formalization of a published result. Source: arXiv:2612.06685

A $\mathbb{Z}_6$-labeling $f$ on the edges of a finite bidirected multigraph $G$ is balanced if the number of negative edges on which $f$ takes an odd value is even.
-/

/-- A modular flow f on a signed graph is balanced if an even number of negative edges carry odd flow values. -/
def bidirected_balanced_mod6 {V E : Type*} [Fintype E] (G : BidirectedMultigraph V E) (f : E → ZMod 6) : Prop := Even (Finset.filter (fun e => G.srcDir e * G.tgtDir e = 1 ∧ (f e).val % 2 = 1) Finset.univ).card
