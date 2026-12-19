import AFTD.Prelude

/-!
# boolean_edge_cost

Topic: graphs   Node: 38732f94882a

Provenance: helper lemma. OP-4039, proposed here. Theorem 1.12 of arXiv:2612.24444 yields existence in the bridgeless class with one order-ten exception. The proposed quantitative question asks how many edges must be left uncut relative to unrestricted frustration.

The edge cost of a Boolean labeling of a finite simple graph is the number of unordered edges whose endpoints have the same label.
-/

/-- The edge cost of a Boolean labeling of a finite simple graph is the number of unordered edges whose endpoints have the same label. -/
def boolean_edge_cost {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  (G.edgeFinset.filter fun e =>
    Sym2.lift ⟨fun u v => c u == c v, fun _ _ => by dsimp; rw [Bool.beq_comm]⟩ e).card
