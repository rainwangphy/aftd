import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedMultigraph
import AFTD.Kb.Tcs.BidirectedSignedMultigraphIncidence

/-!
# bidirected_signed_multigraph_has_congruent_lift

Topic: graphs   Node: a21fa9cb178c

Provenance: formalization of a published result. Source: arXiv:2612.06685, Appendix A

Given a bidirected signed multigraph G on finite types V and E with decidable equality on V, an integer-valued edge function f : E → ℤ, and a natural number bound B : ℕ, G admits a congruent integer lift of f with bound B if there exists an integer flow phi : E → ℤ such that: (1) for every vertex v : V, the divergence sum over all e : E of phi(e) * bidirected_signed_multigraph_incidence G e v equals 0; (2) for every edge e : E, 1 ≤ |phi(e)| and |phi(e)| ≤ B; and (3) for every edge e : E, phi(e) ≡ f(e) [ZMOD 6].
-/

/-- An integer flow phi on the same bidirection with 1 <= |phi(e)| <= B and phi(e) = f(e) mod 6. -/
def bidirected_signed_multigraph_has_congruent_lift {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : BidirectedSignedMultigraph V E) (f : E → ℤ) (B : ℕ) : Prop := ∃ phi : E → ℤ,
    (∀ v : V, ∑ e : E, phi e * bidirected_signed_multigraph_incidence G e v = 0) ∧
    (∀ e : E, 1 ≤ |phi e| ∧ |phi e| ≤ B) ∧
    (∀ e : E, phi e ≡ f e [ZMOD 6])
