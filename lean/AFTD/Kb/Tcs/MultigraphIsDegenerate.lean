import AFTD.Prelude
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_is_degenerate

Topic: graphs   Node: dfe8121ffbeb

Provenance: formalization of a published result. Source: arXiv:2612.22875 Section 1.2

A multigraph G on a finite vertex type V is d-degenerate if there exists an ordering of its vertices such that each vertex has at most d edges to preceding vertices in the ordering.
-/

/-- A multigraph is d-degenerate if its vertices can be ordered so each has at most d back-edges. -/
def multigraph_is_degenerate {V : Type*} [Fintype V] (G : Multigraph V) (d : ℕ) : Prop := ∃ e : Equiv (Fin (Fintype.card V)) V,
    ∀ i : Fin (Fintype.card V),
      (∑ j : Fin (Fintype.card V), if j < i then G.mult (e i) (e j) else 0) ≤ d
