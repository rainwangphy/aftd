import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph
import AFTD.Kb.Tcs.BidirectedIncidence

/-!
# bidirected_congruent_eight_lift

Topic: graphs   Node: 645063c57d57

Provenance: formalization of a published result. Source: arXiv:2612.06685

An integer flow phi is a congruent 8-lift of f if phi has divergence zero at every vertex, phi(e) is congruent to f(e) modulo 6 on every edge, and 1 <= |phi(e)| <= 7 for every edge.
-/

/-- An integer flow phi is a congruent 8-lift of f if it is congruent to f modulo 6 and 1 <= |phi(e)| <= 7 everywhere. -/
def bidirected_congruent_eight_lift {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] (G : BidirectedMultigraph V E) (f : E → ZMod 6) (φ : E → ℤ) : Prop := (∀ v : V, ∑ e : E, bidirected_incidence G e v * φ e = 0) ∧ (∀ e : E, (φ e : ZMod 6) = f e) ∧ (∀ e : E, 1 ≤ |φ e| ∧ |φ e| ≤ 7)
