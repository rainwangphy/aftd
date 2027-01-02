import AFTD.Prelude
import AFTD.Kb.Tcs.CapacitatedNetwork
import AFTD.Kb.Tcs.DirectedFlow

/-!
# IntraSessionFeasible

Topic: information   Node: 00f5f8ecf1fc

Provenance: formalization of a published result. Source: arXiv:2612.49229, Lemma 1

A rate pair (R₁, R₂) for a unicast from S to T and a multicast from M to a finite receiver set D (as a Finset V) is feasible with intra-session coding on a capacitated network net if there exist a directed flow f of value R₁ from S to T and non-negative numbers m on arcs such that for every receiver d in D there exists a directed flow g of value R₂ from M to d satisfying g u v ≤ m u v for all u, v, and for every edge uv (where net.G.Adj u v), the bidirectional sum f u v + f v u + m u v + m v u does not exceed the edge capacity net.cap s(u, v).
-/

/-- Intra-session coding feasibility characterization for one unicast and one multicast (Lemma 1). -/
def IntraSessionFeasible {V : Type} [Fintype V] [DecidableEq V]
    (net : CapacitatedNetwork V) (S T M : V) (D : Finset V) (R₁ R₂ : ℝ) : Prop :=
  ∃ (f : V → V → ℝ) (m : V → V → ℝ),
    DirectedFlow S T R₁ f ∧
    (∀ u v, 0 ≤ m u v) ∧
    (∀ d ∈ D, ∃ g : V → V → ℝ, DirectedFlow M d R₂ g ∧ ∀ u v, g u v ≤ m u v) ∧
    (∀ u v, net.G.Adj u v → f u v + f v u + m u v + m v u ≤ net.cap s(u, v))
