import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedSignedMultigraph
import AFTD.Kb.Tcs.BidirectedSignedMultigraphIncidence

/-!
# bidirected_signed_multigraph_is_balanced_mod_six_flow

Topic: graphs   Node: bf32c4eba4d4

Provenance: formalization of a published result. Source: arXiv:2612.06685, Appendix A

A function f from the edges to {1, 2, 3, 4, 5} is a balanced nowhere-zero Z/6Z flow if the signed incidence sum at every vertex is zero modulo 6 and the number of negative edges on which f is odd is even.
-/

/-- A balanced nowhere-zero Z/6Z flow: residues in {1..5}, zero divergence mod 6, and an even number of negative edges carrying odd values. -/
def bidirected_signed_multigraph_is_balanced_mod_six_flow {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (G : BidirectedSignedMultigraph V E) (f : E → ℤ) : Prop := (∀ e : E, 1 ≤ f e ∧ f e ≤ 5) ∧
  (∀ v : V, (∑ e : E, f e * bidirected_signed_multigraph_incidence G e v) ≡ 0 [ZMOD 6]) ∧
  Even (Finset.filter (fun e => G.isNeg e ∧ Odd (f e)) Finset.univ).card
